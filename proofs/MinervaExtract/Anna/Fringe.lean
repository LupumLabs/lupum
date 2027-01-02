import Anna.Advance

/-! Strip a shared sequence of complete scalars. Either the shared
    bytes end at most three bytes later, or one of the runs does. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.classes Anna.Classes Anna.Utf8

namespace Anna.Bulk

private def Boundary (xs : Bytes) (at_ : Nat) : Prop :=
  ∃ p q, xs = p ++ q ∧ Text p ∧ Text q ∧ p.length ≤ at_ ∧ at_ ≤ p.length + 3

private theorem grow {t xs : Bytes} (head : Text t) (small : t.length ≤ 4) (rest : Text xs)
    (ih : ∀ n, n ≤ xs.length → Boundary xs n) (n : Nat) (fits : n ≤ (t ++ xs).length) :
    Boundary (t ++ xs) n := by
  rw [List.length_append] at fits
  by_cases lt : n < t.length
  · exact ⟨[], _, rfl, .empty, (text_append head _).mpr rest, Nat.zero_le _, by simp; omega⟩
  obtain ⟨p, q, rfl, txt, tail, lo, hi⟩ := ih (n - t.length) (by omega)
  exact ⟨t ++ p, q, (List.append_assoc _ _ _).symm, (text_append head _).mpr txt, tail,
    by rw [List.length_append]; omega, by rw [List.length_append]; omega⟩

private theorem boundary {xs : Bytes} (valid : Text xs) (n : Nat) (fits : n ≤ xs.length) :
    Boundary xs n := by
  induction valid generalizing n with
  | empty => exact ⟨[], [], rfl, .empty, .empty, Nat.zero_le _, by simp at *; omega⟩
  | one h t ih => exact grow (.one h .empty) (by simp) t ih n fits
  | two h j t ih => exact grow (.two h j .empty) (by simp) t ih n fits
  | three h j t ih => exact grow (.three h j .empty) (by simp) t ih n fits
  | four h j k t ih => exact grow (.four h j k .empty) (by simp) t ih n fits

/-- The lengths of the two runs are fixed. Both suffixes are arbitrary,
    but a skip must preserve the very same suffixes. -/
def Shared (a : Class) (run room : Nat) (x y : Bytes) (n : Nat) : Prop :=
  ∃ u v z, Text u ∧ u.length = room ∧ (∀ b ∈ v, Allows a b) ∧ v.length = run ∧
    z <+: u ++ x ∧ z <+: v ++ y ∧ z.length = n

private def Finish (a : Class) (run room : Nat) (x y : Bytes) (distance n : Nat) : Prop :=
  let bound := min run room
  Shared a (run - bound + distance) (room - bound + distance) x y n

variable {a : Class} {run room n : Nat} {x y : Bytes}

private theorem split (h : Shared a run room x y n) :
    MatchLength (Writes a) (Finish a run room x y) (min run room) n := by
  obtain ⟨u, v, z, txt, size, allowed, width, left, right, len⟩ := h
  obtain ⟨p, q, rfl, head, tail, lo, hi⟩ :=
    boundary txt (min n (min run room)) (by omega)
  rw [List.append_assoc] at left
  obtain ⟨rest, rfl⟩ := List.prefix_of_prefix_length_le
    (List.prefix_append p (q ++ x)) left (by omega)
  obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append p rest).trans right) (List.prefix_append v y) (by omega)
  rw [List.append_assoc, List.prefix_append_right_inj] at right
  rw [List.prefix_append_right_inj] at left
  rw [List.length_append] at size width len
  refine ⟨p.length, ⟨p, head, rfl, fun b mem => allowed b (by simp [mem])⟩, by omega, ?_⟩
  right
  refine ⟨rest.length, ?_, by omega, by omega⟩
  exact ⟨q, w, rest, tail, by omega, fun b mem => allowed b (by simp [mem]), by omega,
    left, right, rfl⟩

private theorem start (live : ∃ b, Allows a b) (m r : Nat) (x y : Bytes) :
    Shared a m r x y 0 := by
  obtain ⟨b, ok⟩ := live
  obtain ⟨u, size, txt⟩ := Utf8.complete .Ready r (Nat.zero_le r)
  refine ⟨u, List.replicate m b, [], txt, size, ?_, List.length_replicate,
    List.nil_prefix, List.nil_prefix, rfl⟩
  intro d mem
  rw [(List.mem_replicate.mp mem).2]
  exact ok

private theorem prepend {k m : Nat} (block : Writes a k) (fits : k ≤ min run room)
    (suffix : Shared a (run - k) (room - k) x y m) (le : n ≤ k + m) :
    Shared a run room x y n := by
  obtain ⟨p, head, len, bytes⟩ := block
  obtain ⟨u, v, z, txt, size, allowed, width, left, right, rest⟩ := suffix
  refine ⟨p ++ u, p ++ v, (p ++ z).take n, (text_append head _).mpr txt,
    by rw [List.length_append]; omega, ?_, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · intro b mem
    exact (List.mem_append.mp mem).elim (bytes b) (allowed b)
  · rw [List.append_assoc]
    exact (List.take_prefix _ _).trans ((List.prefix_append_right_inj p).mpr left)
  · rw [List.append_assoc]
    exact (List.take_prefix _ _).trans ((List.prefix_append_right_inj p).mpr right)
  · rw [List.length_take, List.length_append]
    omega

private theorem shared_iff (live : ∃ b, Allows a b) :
    Shared a run room x y n ↔
      MatchLength (Writes a) (Finish a run room x y) (min run room) n := by
  refine ⟨split, ?_⟩
  rintro ⟨k, block, fit, stop | ⟨m, suffix, _, limit⟩⟩
  · exact prepend block fit (start live _ _ _ _) (by omega)
  · unfold Finish at suffix
    dsimp only at suffix
    rw [show run - min run room + (min run room - k) = run - k by omega,
        show room - min run room + (min run room - k) = room - k by omega] at suffix
    exact prepend block fit suffix limit

/-- Preserves every observable length, including ends within a scalar and
    matches extending arbitrarily far into the same two following fields. -/
theorem shared_exact (no : NonAscii a) {run room bytes : Std.Usize}
    (skip : a.advance run room = ok (.Bulk bytes)) (x y : Bytes) (length : Nat) :
    Shared a run.val room.val x y length ↔
      Shared a (run.val - bytes.val) (room.val - bytes.val) x y (length - bytes.val) := by
  obtain ⟨pos, fits, ⟨p, _, size, good⟩, _, preserve⟩ := concrete no skip
  have live : ∃ b, Allows a b := by
    cases p with
    | nil => simp at size; omega
    | cons b rest => exact ⟨b, good b (by simp)⟩
  have same : Finish a (run.val - bytes.val) (room.val - bytes.val) x y =
      Finish a run.val room.val x y := by
    unfold Finish
    have l : run.val - bytes.val - min (run.val - bytes.val) (room.val - bytes.val) =
        run.val - min run.val room.val := by omega
    have r : room.val - bytes.val - min (run.val - bytes.val) (room.val - bytes.val) =
        room.val - min run.val room.val := by omega
    simp only [l, r]
  rw [shared_iff live, shared_iff live, same,
    show min (run.val - bytes.val) (room.val - bytes.val) = min run.val room.val - bytes.val by omega]
  exact preserve _ _

/-- info: 'Anna.Bulk.shared_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shared_exact

private theorem ascii_text {xs : Bytes} (ascii : ∀ b ∈ xs, b.val ≤ 127) : Text xs := by
  induction xs with
  | nil => exact .empty
  | cons a xs ih =>
    exact .one (ascii _ List.mem_cons_self) (ih (fun b mem => ascii b (List.mem_cons_of_mem _ mem)))

private theorem write_ascii (low : Share a (.Range 0#u8 127#u8)) (n : Nat) : Writes a n := by
  obtain ⟨b, h, _, small⟩ := low
  refine ⟨List.replicate n b, ascii_text ?_, List.length_replicate, ?_⟩
  · intro c mem
    rwa [(List.mem_replicate.mp mem).2]
  · intro c mem
    rwa [(List.mem_replicate.mp mem).2]

/-- A run containing ASCII can absorb any number of padding bytes.
    In the mixed case, stop just before any scalar crossing its end. -/
theorem ascii_exact (low : Share a (.Range 0#u8 127#u8)) {k : Nat}
    (fits : k ≤ min run room)
    (edge : room ≤ run ∨ ¬ Share a (.Range 128#u8 255#u8) ∨ k ≤ run - 3) :
    Shared a run room x y n ↔ Shared a (run - k) (room - k) x y (n - k) := by
  have live : ∃ b, Allows a b := by
    obtain ⟨b, allow, _⟩ := low
    exact ⟨b, allow⟩
  refine ⟨?_, fun h => prepend (write_ascii low k) fits h (by omega)⟩
  intro shared
  by_cases short : n ≤ min run room
  · exact prepend (write_ascii low (n - k)) (by omega) (start live _ _ _ _) (by omega)
  obtain ⟨u, v, z, txt, size, allowed, len, left, right, width⟩ := shared
  have aligned : ∃ p q, u = p ++ q ∧ Text q ∧ k ≤ p.length ∧ p.length ≤ min run room := by
    by_cases full : room ≤ run
    · exact ⟨u, [], (List.append_nil _).symm, .empty, by omega, by omega⟩
    rcases edge.resolve_left full with ascii | mixed
    · have pre := List.prefix_of_prefix_length_le (List.prefix_append v y) right (by omega)
      obtain ⟨rest, rfl⟩ := List.prefix_of_prefix_length_le (pre.trans left)
        (List.prefix_append u x) (by omega)
      have front : Text v := by
        apply ascii_text
        intro c mem
        have small : c.val < 256 := c.hBounds
        by_contra bad
        exact ascii ⟨c, allowed c mem, by change 128 ≤ c.val ∧ c.val ≤ 255; omega⟩
      exact ⟨v, rest, rfl, (text_append front _).mp txt, by omega, by omega⟩
    · obtain ⟨p, q, eq, _, tail, lo, hi⟩ := boundary txt run (by omega)
      exact ⟨p, q, eq, tail, by omega, by omega⟩
  obtain ⟨p, q, rfl, tail, lo, hi⟩ := aligned
  rw [List.append_assoc] at left
  obtain ⟨rest, rfl⟩ := List.prefix_of_prefix_length_le
    (List.prefix_append p (q ++ x)) left (by omega)
  obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append p rest).trans right) (List.prefix_append v y) (by omega)
  rw [List.append_assoc, List.prefix_append_right_inj] at right
  rw [List.prefix_append_right_inj] at left
  rw [List.length_append] at width size len
  refine prepend (write_ascii low (p.length - k)) (by omega) (m := rest.length) ?_ (by omega)
  exact ⟨q, w, rest, tail, by omega, fun b mem => allowed b (by simp [mem]), by omega,
    left, right, rfl⟩

/-- info: 'Anna.Bulk.ascii_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ascii_exact

end Anna.Bulk

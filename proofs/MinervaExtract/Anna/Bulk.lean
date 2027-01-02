import Anna.Residues
import Anna.Budgets

/-! Keep twelve bytes at the end of a run. A terminal partial scalar
    can use up to three of them. The closest reachable whole boundary
    is at most three bytes earlier. Six bytes then remain for residues. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.classes

namespace Anna.Bulk

structure Skip (s : Widths) (bound bytes : Nat) : Prop where
  room : bytes ≤ bound - 12
  complete : Reach s bytes
  cancel : ∀ k, bound ≤ k + 6 → bytes ≤ k ∧ (Reach s k ↔ Reach s (k - bytes))

private theorem divides {s : Widths} {w : Nat} (h : Has s w) : period s ∣ w := by
  obtain ⟨x, y, z⟩ := s
  cases x <;> cases y <;> cases z <;> simp [period, Has] at h ⊢ <;> omega

theorem cancel {s : Widths} {w : Nat} (h : Has s w) (bound k : Nat)
    (room : k * w ≤ bound - 12) : Skip s bound (k * w) := by
  refine ⟨room, tile h k, ?_⟩
  intro n near
  by_cases zero : k * w = 0
  · simp [zero]
  have big : 6 ≤ n - k * w := by omega
  have multiple : period s ∣ k * w := dvd_mul_of_dvd_right (divides h) k
  rw [residues s w n h (by omega), residues s w _ h big,
    Nat.dvd_sub_iff_left (by omega) multiple]
  exact ⟨by omega, Iff.rfl⟩

/-- info: 'Anna.Bulk.cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cancel

theorem bulk_exact {s : Widths} (bound width : Std.Usize) (h : Has s width.val) :
    ∃ bytes, bulk bound width = ok bytes ∧ Skip s bound.val bytes.val ∧
      bytes.val = (bound.val - 12) / width.val * width.val := by
  have limits := available h
  let left := core.num.Usize.saturating_sub bound 12#usize
  have len : left.val = bound.val - 12 := Budgets.saturated _ _
  obtain ⟨q, div, qv⟩ := UScalar.div_spec left (y := width) (by omega)
  have room : q.val * width.val ≤ bound.val - 12 := by
    rw [qv, len]
    exact Nat.div_mul_le_self _ _
  obtain ⟨bytes, mul, val⟩ := spec_imp_exists
    (UScalar.mul_spec (x := q) (y := width) (by
      apply le_trans room
      exact (Nat.sub_le _ _).trans (by scalar_tac)))
  refine ⟨bytes, ?_, ?_, by rw [val, qv, len]⟩
  · unfold bulk
    simp only [lift, bind_tc_ok]
    unfold left at div
    rw [div, bind_tc_ok, mul]
  · rw [val]
    exact cancel h _ _ room

/-- info: 'Anna.Bulk.bulk_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bulk_exact

/-- After the last whole scalar, a match can stop in a partial scalar,
    or cross the boundary and continue arbitrarily far on other fields.
    The continuation sees the remaining distance and its own match length. -/
def MatchLength (whole : Nat → Prop) (finish : Nat → Nat → Prop) (bound length : Nat) : Prop :=
  ∃ k, whole k ∧ k ≤ bound ∧
    (length ≤ k ∨ ∃ n, finish (bound - k) n ∧ (n ≤ 3 ∨ bound ≤ k + 3) ∧ length ≤ k + n)

/-- The same continuation works at every short and long prefix length.
    A witness ending before the retained fringe can use pure repetition. -/
theorem preserves {s : Widths} {w bound bytes : Nat} (width : Has s w)
    (skip : Skip s bound bytes) (finish : Nat → Nat → Prop) (length : Nat) :
    MatchLength (Reach s) finish bound length ↔ MatchLength (Reach s) finish (bound - bytes) (length - bytes) := by
  have room := skip.room
  constructor
  · rintro ⟨k, reachable, inside, stop⟩
    by_cases close : bound ≤ k + 6
    · have ⟨fits, eq⟩ := skip.cancel _ close
      refine ⟨k - bytes, eq.mp reachable, by omega, ?_⟩
      rcases stop with h | ⟨n, done, end_, len⟩
      · exact .inl (by omega)
      · exact .inr ⟨n, by rwa [show bound - bytes - (k - bytes) = bound - k by omega],
          by omega, by omega⟩
    · obtain ⟨best, full, fits, far⟩ := near width (bound - bytes)
      refine ⟨best, full, fits, .inl ?_⟩
      rcases stop with h | ⟨n, done, end_, len⟩ <;> omega
  · rintro ⟨k, reachable, inside, stop⟩
    refine ⟨bytes + k, skip.complete.add reachable, by omega, ?_⟩
    rcases stop with h | ⟨n, done, end_, len⟩
    · exact .inl (by omega)
    · exact .inr ⟨n, by rwa [← Nat.sub_sub], by omega, by omega⟩

/-- info: 'Anna.Bulk.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms preserves

end Anna.Bulk

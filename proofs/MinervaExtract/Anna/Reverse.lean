import Anna.Blocks

/-! A tag case is seeded from the original interval block and then
    expanded in place. Earlier cases still need those same inputs. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.paths
open Anna.Paths Anna.Construct Anna.Columns Anna.Choices Anna.Branches
open Anna.Expansion Anna.Spread Anna.Blocks

namespace Anna.Reverse

/-- Static child traversal from the last case to the first. The
    destination index and the block copy come from seed_case. -/
structure CasesRun {S : Type} (src : Source S) (extend : Extend S) where
  run : Cases S → Sizes → Std.Usize → Std.Usize → Std.Usize → Result Sizes
  done : ∀ buf first inputs, run [] buf first first inputs = ok buf
  visit : ∀ xs (x : Std.U8 × S) buf first stop inputs dest seeded later,
    seed_case buf first stop inputs (src.count x.2) = ok (dest, seeded) →
    extend x.2 seeded dest inputs = ok later →
    run (xs ++ [x]) buf first stop inputs = run xs later first dest inputs

private theorem copy {buf seeded : Sizes} {start dest stride peak : Nat}
    (safe : Ready buf start stride peak)
    (seed : Window buf seeded dest (dest + stride) (Copies buf start dest)) :
    Ready seeded dest stride peak := by
  intro j hj
  obtain ⟨r, old, good, margin⟩ := safe j hj
  have now := seed.2.1 (dest + j) (by omega) (by omega)
  rw [Copies, Nat.add_sub_cancel_left, old] at now
  exact ⟨r, now, good, margin⟩

private theorem saved {buf seeded later : Sizes} {start dest stride peak paths : Nat}
    {a : Routes.Attains} (safe : Ready buf start stride peak) (apart : start + stride ≤ dest)
    (seed : Window buf seeded dest (dest + stride) (Copies buf start dest))
    (right : Expanded seeded later dest stride paths a) : Ready later start stride peak := by
  intro j hj
  obtain ⟨r, old, good, margin⟩ := safe j hj
  refine ⟨r, ?_, good, margin⟩
  rw [right.2.1 _ (.inl (by omega)), seed.2.2 _ (.inl (by omega)), old]

theorem cases_exact {S : Type} {src : Source S} {extend : Extend S} {d : Nat}
    (walk : CasesRun src extend) {xs : Cases S} {ns : List Std.U32} {label : Label} {peak : Nat}
    (f : Group src d xs ns label peak) (nonempty : xs ≠ [])
    (child : ∀ v a t c, Built src d v a t c → Correct extend v a t c)
    (buf : Sizes) (first stop inputs : Std.Usize)
    (endAt : stop.val = first.val + inputs.val * Routes.total ns)
    (space : stop.val ≤ buf.length) (safe : Ready buf first.val inputs.val peak) :
    ∃ out, walk.run xs buf first stop inputs = ok out ∧
      Expanded buf out first.val inputs.val (Routes.total ns) (Body (tags xs) ns label) := by
  induction xs using List.reverseRecOn generalizing ns buf stop with
  | nil => contradiction
  | append_singleton xs x ih =>
    obtain ⟨ms, n, size, rfl, earlier, valid, fit, fresh⟩ := Blocks.last f
    have laterPos := (certify valid).positive
    have sum : Routes.total (ms ++ [n]) = Routes.total ms + n.val := by simp [Routes.total]
    rw [sum] at endAt
    obtain ⟨dest, seeded, run, at_, seed⟩ :=
      seed_exact buf first stop inputs n (Routes.total ms) laterPos endAt space
    have room : dest.val + inputs.val * n.val ≤ seeded.length := by
      rw [seed.1, at_, Nat.add_assoc, ← Nat.mul_add, ← endAt]
      exact space
    obtain ⟨later, expand, right⟩ := child _ _ _ _ valid seeded dest inputs room
      ((copy safe seed).less fit)
    rw [← (stored valid).2] at run
    rw [walk.visit _ _ _ _ _ _ _ _ _ run expand]
    by_cases nil : xs = []
    · subst xs
      have no : ms = [] := by simpa using earlier.rows.length_eq.symm
      subst ms
      have eq : dest = first := by rw [UScalar.eq_equiv]; simpa [Routes.total] using at_
      subst dest
      have unmodified := same_block seed
      subst seeded
      refine ⟨later, walk.done _ _ _, ?_⟩
      simpa [tags, single, Routes.total] using right
    · have pos := positive earlier nil
      have apart : first.val + inputs.val ≤ dest.val := by
        rw [at_]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _
      have place : dest.val ≤ later.length := by
        rw [right.1]
        omega
      obtain ⟨out, done, left⟩ := ih earlier nil later dest at_ place (saved safe apart seed right)
      refine ⟨out, done, ?_⟩
      have names : tags (xs ++ [x]) = tags xs ++ [x.1] := by simp [tags]
      rw [sum, names, Blocks.append earlier fresh]
      rw [at_] at right seed
      exact union pos laterPos seed right left

/-- info: 'Anna.Reverse.cases_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cases_exact

end Anna.Reverse

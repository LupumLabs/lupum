import Anna.JsonSkip

/-! Too many short items would end the branch inside the opaque
    run. Drop full-width items wholly before its right edge. -/

set_option autoImplicit false

open Anna.Paths Anna.Search Anna.JsonSkip

namespace Anna.CoveredItems

variable {a : Language} {w k slack offset cap : Nat} {ps : List Bytes}

def Bounded (a : Language) (w : Nat) := ∀ x, a x → x.length ≤ w

private theorem total (limit : Bounded a w) (ok : Spells a ps) :
    ps.flatten.length ≤ ps.length * w := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have short := limit x (ok x (by simp))
    have tail := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem complete (exact_ : ∀ x, a x → x.length = w) (ok : Spells a ps) :
    ps.flatten.length = ps.length * w := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    have fixed := exact_ x (ok x (by simp))
    have tail := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul, fixed, tail]
    omega

private theorem remove (limit : Bounded a w) (ok : Spells a ps)
    (count : k + slack ≤ ps.length) (budget : ps.length * w ≤ ps.flatten.length + slack) :
    ∃ xs, Spells a xs ∧ xs.length + k = ps.length ∧
      xs.flatten.length + k * w = ps.flatten.length := by
  induction ps generalizing k slack with
  | nil =>
    simp only [List.length_nil] at count
    have empty : k = 0 := by omega
    exact ⟨[], by simp [Spells, empty]⟩
  | cons x ps ih =>
    have head := ok x (by simp)
    have tail : Spells a ps := fun y h => ok y (List.mem_cons_of_mem _ h)
    rw [List.length_cons] at count ⊢
    rw [List.length_cons, Nat.succ_mul, List.flatten_cons, List.length_append] at budget
    rw [List.flatten_cons, List.length_append]
    cases k with
    | zero => exact ⟨x :: ps, ok, by simp⟩
    | succ k =>
      by_cases full : x.length = w
      · obtain ⟨ys, valid, len, used⟩ := ih tail (k := k) (slack := slack) (by omega) (by omega)
        exact ⟨ys, valid, by omega, by rw [Nat.succ_mul]; omega⟩
      · have short := limit x head
        have later := total limit tail
        obtain ⟨ys, valid, len, used⟩ := ih tail (k := k + 1) (slack := slack - 1)
          (by omega) (by omega)
        refine ⟨x :: ys, by simpa [Spells] using And.intro head valid,
          by rw [List.length_cons]; omega, ?_⟩
        rw [List.flatten_cons, List.length_append]
        omega

theorem preserve {trailer rest : Bytes} (limit : Bounded a w)
    (peak : ∃ x, a x ∧ x.length = w) (count : k ≤ cap)
    (fit : (k + slack) * w + trailer.length ≤ offset)
    (budget : (∀ x, a x → x.length = w) ∨ cap * w + trailer.length ≤ offset + slack + 1) :
    Beyond a cap trailer offset rest ↔ Beyond a (cap - k) trailer (offset - k * w) rest := by
  have enough : k * w ≤ offset :=
    (Nat.mul_le_mul_right w (Nat.le_add_right k slack)).trans (by omega)
  constructor
  · rintro ⟨ps, len, ok, past⟩
    have totalBytes := past.1
    rw [List.length_append] at totalBytes
    have more : k + slack ≤ ps.length := by
      by_contra! lt
      have := (total limit ok).trans (Nat.mul_le_mul_right w lt.le)
      omega
    have close : ps.length * w ≤ ps.flatten.length + slack := by
      rcases budget with allFull | small
      · rw [complete allFull ok]; omega
      · have := Nat.mul_le_mul_right w len
        omega
    let first := ps.take (k + slack)
    let last := ps.drop (k + slack)
    have eq : first ++ last = ps := List.take_append_drop _ _
    have size : first.length = k + slack := by
      rw [List.length_take, Nat.min_eq_left more]
    rw [← eq] at ok len past close
    obtain ⟨front, back⟩ := spells_append.mp ok
    rw [List.length_append] at len close
    rw [Nat.add_mul, List.flatten_append, List.length_append] at close
    have high := total limit back
    obtain ⟨xs, valid, items, bytes⟩ := remove limit front size.ge (by omega)
    refine ⟨xs ++ last, by rw [List.length_append]; omega, spells_append.mpr ⟨valid, back⟩, ?_⟩
    rw [List.flatten_append, List.append_assoc] at past ⊢
    have low := total limit front
    rw [size] at low
    exact (shorten (by omega) bytes.symm).mp past
  · obtain ⟨x, ok, rfl⟩ := peak
    exact prepend ok count enough

/-- info: 'Anna.CoveredItems.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms preserve

end Anna.CoveredItems

import Anna.Types

/-! Paths in a layout can disagree only at a field boundary with an unread selector. -/

set_option autoImplicit false

open Aeneas

namespace Anna.Paths

abbrev Bytes := List Std.U8

/-- A fixed field uses either the same predicate in both passes or a weaker
    locator. Literal and content checks can be deferred because they have a
    spelling at every admitted width. -/
structure Field where
  width : Nat
  verify : Bytes → Prop
  locate : Bytes → Prop
  erase : ∀ b, verify b → locate b
  inhabited : ∃ b, b.length = width ∧ verify b

/-- Widths and selectors are visible before their descendants. Limit restricts
    a frame payload or the outer ceiling. Mixed radix only numbers paths. -/
inductive Layout where
  | field (f : Field)
  | seq (left right : Layout) (radix : Nat)
  | select (width : Nat) (allows : Bytes → Prop) (child : Bytes → Layout)
      (offset : Bytes → Nat)
  | limit (accepts : Nat → Prop) (body : Layout)

def Encodes : Layout → Bool → Nat → Bytes → Prop
  | .field f, verify, path, xs =>
    path = 0 ∧ xs.length = f.width ∧ (if verify then f.verify xs else f.locate xs)
  | .seq a b radix, verify, path, xs =>
    ∃ i j left right, path = i + radix * j ∧ xs = left ++ right ∧
      Encodes a verify i left ∧ Encodes b verify j right
  | .select width allows child offset, verify, path, xs =>
    ∃ (head tail : Bytes) (i : Nat), head.length = width ∧ allows head ∧ path = offset head + i ∧
      xs = head ++ tail ∧ Encodes (child head) verify i tail
  | .limit accepts body, verify, path, xs =>
    accepts xs.length ∧ Encodes body verify path xs

theorem erase (shape : Layout) (p : Nat) (xs : Bytes) (valid : Encodes shape true p xs) :
    Encodes shape false p xs := by
  induction shape generalizing p xs with
  | field f => exact ⟨valid.1, valid.2.1, f.erase xs valid.2.2⟩
  | seq a b radix iha ihb =>
    obtain ⟨i, j, left, right, rfl, rfl, l, r⟩ := valid
    exact ⟨_, _, _, _, rfl, rfl, iha _ _ l, ihb _ _ r⟩
  | select width allows child offset ih =>
    obtain ⟨head, tail, i, hw, ok, rfl, rfl, h⟩ := valid
    exact ⟨_, _, _, hw, ok, rfl, rfl, ih head i tail h⟩
  | limit accepts body ih =>
    exact ⟨valid.1, ih _ _ valid.2⟩

/-- info: 'Anna.Paths.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms erase

/-- Changing the skipped bytes preserves the chosen path and its byte count. -/
theorem fill (shape : Layout) (p : Nat) (xs : Bytes) (loc : Encodes shape false p xs) :
    ∃ ys, Encodes shape true p ys ∧ ys.length = xs.length := by
  induction shape generalizing p xs with
  | field f =>
    obtain ⟨b, hw, valid⟩ := f.inhabited
    exact ⟨b, ⟨loc.1, hw, valid⟩, hw.trans loc.2.1.symm⟩
  | seq a b radix iha ihb =>
    obtain ⟨i, j, left, right, rfl, rfl, l, r⟩ := loc
    obtain ⟨x, vx, lx⟩ := iha _ _ l
    obtain ⟨y, vy, ly⟩ := ihb _ _ r
    exact ⟨x ++ y, ⟨_, _, _, _, rfl, rfl, vx, vy⟩, by simp [lx, ly]⟩
  | select width allows child offset ih =>
    obtain ⟨head, tail, i, hw, ok, rfl, rfl, h⟩ := loc
    obtain ⟨y, vy, ly⟩ := ih head i tail h
    exact ⟨head ++ y, ⟨_, _, _, hw, ok, rfl, rfl, vy⟩, by simp [ly]⟩
  | limit accepts body ih =>
    obtain ⟨ys, v, len⟩ := ih _ _ loc.2
    exact ⟨ys, ⟨by rw [len]; exact loc.1, v⟩, len⟩

/-- info: 'Anna.Paths.fill' depends on axioms: [propext] -/
#guard_msgs in
#print axioms fill

private theorem comparable {a b xs : Bytes} (left : a <+: xs) (right : b <+: xs)
    (le : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at left right ⊢
  rw [right, List.take_take, min_eq_left le]
  exact left

private theorem left_prefix (a b : Bytes) : a <+: a ++ b := ⟨b, rfl⟩

private theorem drop_prefix {a b c : Bytes} (h : a ++ b <+: a ++ c) : b <+: c := by
  obtain ⟨ys, eq⟩ := h
  exact ⟨ys, List.append_cancel_left (by rwa [List.append_assoc] at eq)⟩

/-- Even the erased language is self-delimiting. -/
theorem unique_encoding (shape : Layout) (i j : Nat) (x y : Bytes)
    (l : Encodes shape false i x) (r : Encodes shape false j y) (pre : x <+: y) : i = j ∧ x = y := by
  induction shape generalizing i j x y with
  | field f => exact ⟨l.1.trans r.1.symm, pre.eq_of_length (l.2.1.trans r.2.1.symm)⟩
  | seq a b radix iha ihb =>
    obtain ⟨a₁, a₂, x₁, x₂, rfl, rfl, hx₁, hx₂⟩ := l
    obtain ⟨b₁, b₂, y₁, y₂, rfl, rfl, hy₁, hy₂⟩ := r
    have lx := (left_prefix x₁ x₂).trans pre
    have ly := left_prefix y₁ y₂
    have same : a₁ = b₁ ∧ x₁ = y₁ := by
      rcases le_total x₁.length y₁.length with le | le
      · exact iha _ _ _ _ hx₁ hy₁ (comparable lx ly le)
      · obtain ⟨p, e⟩ := iha _ _ _ _ hy₁ hx₁ (comparable ly lx le)
        exact ⟨p.symm, e.symm⟩
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨rfl, rfl⟩ := ihb _ _ _ _ hx₂ hy₂ (drop_prefix pre)
    exact ⟨rfl, rfl⟩
  | select width allows child offset ih =>
    obtain ⟨u, xs, _, hu, _, rfl, rfl, hx⟩ := l
    obtain ⟨v, ys, _, hv, _, rfl, rfl, hy⟩ := r
    have len := hu.trans hv.symm
    have p := comparable ((left_prefix u xs).trans pre) (left_prefix v ys) len.le
    have eq := p.eq_of_length len
    subst v
    obtain ⟨rfl, rfl⟩ := ih u _ _ _ _ hx hy (drop_prefix pre)
    exact ⟨rfl, rfl⟩
  | limit accepts body ih => exact ih _ _ _ _ l.2 r.2 pre

/-- info: 'Anna.Paths.unique_encoding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms unique_encoding

private theorem tail_prefix {x y z : Bytes} (head : x <+: z) (observed : z <+: x ++ y) :
    z.drop x.length <+: y := by
  obtain ⟨xs, rfl⟩ := head
  simpa using drop_prefix observed

/-- Splice a verified prefix into any located path, keeping that path's size.
    In a record, reaching the right field forces the same complete left field.
    Reaching a child likewise forces the same tag or length. -/
theorem splice (shape : Layout) (i j : Nat) (x y input : Bytes)
    (verified : Encodes shape true i x) (located : Encodes shape false j y)
    (vx : input <+: x) (ly : input <+: y) :
    ∃ z, Encodes shape true j z ∧ input <+: z ∧ z.length = y.length := by
  induction shape generalizing i j x y input with
  | field f =>
    have eq := verified.1.trans located.1.symm
    exact ⟨x, eq ▸ verified, vx, verified.2.1.trans located.2.1.symm⟩
  | limit accepts body ih =>
    obtain ⟨z, ok, prefixZ, len⟩ := ih _ _ _ _ _ verified.2 located.2 vx ly
    exact ⟨z, ⟨by rw [len]; exact located.1, ok⟩, prefixZ, len⟩
  | seq a b radix iha ihb =>
    obtain ⟨_, _, x₁, x₂, rfl, rfl, hx₁, hx₂⟩ := verified
    obtain ⟨_, _, y₁, y₂, rfl, rfl, hy₁, hy₂⟩ := located
    by_cases early : input.length ≤ min x₁.length y₁.length
    · obtain ⟨sx, sy⟩ := le_min_iff.mp early
      obtain ⟨z₁, left, pre, len₁⟩ := iha _ _ _ _ _ hx₁ hy₁
        (comparable vx (left_prefix _ _) sx) (comparable ly (left_prefix _ _) sy)
      obtain ⟨z₂, right, len₂⟩ := fill _ _ _ hy₂
      exact ⟨z₁ ++ z₂, ⟨_, _, _, _, rfl, rfl, left, right⟩,
        pre.trans (left_prefix _ _), by simp [len₁, len₂]⟩
    have real := erase _ _ _ hx₁
    have eq : x₁ = y₁ := by
      rcases le_total x₁.length y₁.length with h | h
      · have seen := comparable (left_prefix x₁ x₂) vx (by omega)
        exact (unique_encoding _ _ _ _ _ real hy₁ (comparable (seen.trans ly) (left_prefix _ _) h)).2
      · have seen := comparable (left_prefix y₁ y₂) ly (by omega)
        exact (unique_encoding _ _ _ _ _ hy₁ real (comparable (seen.trans vx) (left_prefix _ _) h)).2.symm
    subst y₁
    obtain ⟨rfl, _⟩ := unique_encoding _ _ _ _ _ real hy₁ (List.prefix_refl _)
    have head := comparable (left_prefix x₁ x₂) vx (by omega)
    obtain ⟨tail, good, pre, len⟩ := ihb _ _ _ _ _ hx₂ hy₂
      (tail_prefix head vx) (tail_prefix head ly)
    refine ⟨x₁ ++ tail, ⟨_, _, _, _, rfl, rfl, hx₁, good⟩, ?_, by simp [len]⟩
    obtain ⟨rest, rfl⟩ := head
    simp only [List.drop_left] at pre
    obtain ⟨suffix, eq⟩ := pre
    exact ⟨suffix, by rw [List.append_assoc, eq]⟩
  | select width allows child offset ih =>
    obtain ⟨u, xs, _, hu, _, rfl, rfl, hx⟩ := verified
    obtain ⟨v, ys, _, hv, ok, rfl, rfl, hy⟩ := located
    by_cases early : input.length ≤ width
    · obtain ⟨z, good, len⟩ := fill _ _ _ hy
      have pre := comparable ly (left_prefix v ys) (by omega)
      exact ⟨v ++ z, ⟨_, _, _, hv, ok, rfl, rfl, good⟩,
        pre.trans (left_prefix _ _), by simp [len]⟩
    have head := comparable (left_prefix u xs) vx (by omega)
    have same := comparable head (comparable (left_prefix v ys) ly (by omega)) (by omega)
    have eq := same.eq_of_length (hu.trans hv.symm)
    subst v
    obtain ⟨z, good, pre, len⟩ := ih u _ _ _ _ _ hx hy
      (tail_prefix head vx) (tail_prefix head ly)
    refine ⟨u ++ z, ⟨_, _, _, hu, ok, rfl, rfl, good⟩, ?_, by simp [len]⟩
    obtain ⟨rest, rfl⟩ := head
    simp only [List.drop_left] at pre
    obtain ⟨suffix, eq⟩ := pre
    exact ⟨suffix, by rw [List.append_assoc, eq]⟩

/-- info: 'Anna.Paths.splice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms splice

end Anna.Paths

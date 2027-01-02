import Anna.Columns

/-! Numbering ignores singleton paths. Their sizes commute with every
    other field and can be added together at the end of a record. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix
open Anna.Paths Anna.Routes Anna.Expansion Anna.Budgets Anna.Nodes Anna.Columns

namespace Anna.Deferred

def Shift (common : Size) (body : Layout) : Attains := fun p n =>
  ∃ c x, Contains common c ∧ Widths body p x ∧ n = c + x

theorem empty (common : Size) :
    Shift common (.field (Leaves.opaqueBytes 0)) = fun p n => p = 0 ∧ Contains common n := by
  funext p n
  apply propext
  constructor
  · rintro ⟨c, x, room, ⟨xs, ⟨eq, len, _⟩, rfl⟩, rfl⟩
    change xs.length = 0 at len
    exact ⟨eq, by simpa only [len, Nat.add_zero]⟩
  · rintro ⟨rfl, good⟩
    exact ⟨n, 0, good, ⟨[], ⟨rfl, rfl, trivial⟩, rfl⟩, rfl⟩

/-- info: 'Anna.Deferred.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty

theorem zero (body : Layout) : Shift (fixed 0#usize) body = Widths body := by
  funext p n
  apply propext
  constructor
  · rintro ⟨c, x, inside, hit, rfl⟩
    have eq : c = 0 := Nat.eq_zero_of_le_zero inside.2
    rwa [eq, Nat.zero_add]
  · intro hit
    exact ⟨0, n, ⟨le_rfl, le_rfl⟩, hit, (Nat.zero_add _).symm⟩

/-- info: 'Anna.Deferred.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero

variable {S : Type} {ops : Scan S} {s : S} {a b : Layout} {head : Size} {count : Std.U32}

theorem singleton (good : Certified ops s a head count) (one : count.val = 1) :
    Widths a = fun i x => i = 0 ∧ Contains head x := by
  obtain ⟨_, _, bounds, span, _⟩ := good.path 0#u32 good.positive
  rw [bounds.cached one] at span
  funext i x
  apply propext
  constructor
  · rintro ⟨xs, value, rfl⟩
    have lt := good.complete _ _ value
    have eq : i = 0 := by omega
    subst i
    exact ⟨rfl, (span.2 _).mpr ⟨xs, value, rfl⟩⟩
  · rintro ⟨rfl, inside⟩
    exact (span.2 x).mp inside

/-- info: 'Anna.Deferred.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms singleton

theorem delay (good : Certified ops s a head count) (one : count.val = 1)
    {common sum : Size} (body : Layout)
    (addition : ∀ k, Contains sum k ↔ ∃ x y, Contains common x ∧ Contains head y ∧ k = x + y) :
    Shift sum body = Shift common (.seq a body count.val) := by
  funext p k
  apply propext
  constructor
  · rintro ⟨n, m, pair, ⟨ys, value, rfl⟩, rfl⟩
    obtain ⟨x, y, prior, field, rfl⟩ := (addition _).mp pair
    have hit : Widths a 0 y := by rw [singleton good one]; exact ⟨rfl, field⟩
    obtain ⟨xs, left, rfl⟩ := hit
    exact ⟨x, _, prior, ⟨xs ++ ys, ⟨0, p, xs, ys, by simp [one], rfl, left, value⟩, rfl⟩,
      by rw [List.length_append]; omega⟩
  · rintro ⟨x, _, prior, ⟨_, ⟨i, j, xs, ys, rfl, rfl, left, right⟩, rfl⟩, rfl⟩
    have hit : Widths a i xs.length := ⟨_, left, rfl⟩
    rw [singleton good one] at hit
    rw [hit.1, one, Nat.one_mul, Nat.zero_add]
    exact ⟨_, _, (addition _).mpr ⟨x, xs.length, prior, hit.2, rfl⟩,
      ⟨ys, right, rfl⟩, by rw [List.length_append]; omega⟩

/-- info: 'Anna.Deferred.delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delay

theorem expand (good : Certified ops s a head count) {n : Nat} (common : Size)
    (tail : ∀ p xs, Encodes b true p xs → p < n) :
    recordSizes count.val n (Widths a) (Shift common b) =
      Shift common (.seq a b count.val) := by
  funext p k
  apply propext
  constructor
  · rintro ⟨i, j, _, _, _, _, rfl, ⟨xs, left, rfl⟩, ⟨c, _, extra, ⟨ys, right, rfl⟩, rfl⟩, rfl⟩
    exact ⟨c, _, extra, ⟨xs ++ ys, ⟨i, j, xs, ys, rfl, rfl, left, right⟩, rfl⟩,
      by rw [List.length_append]; omega⟩
  · rintro ⟨c, _, extra, ⟨_, ⟨i, j, xs, ys, rfl, rfl, left, right⟩, rfl⟩, rfl⟩
    exact ⟨i, j, _, _, good.complete _ _ left, tail _ _ right, rfl,
      ⟨xs, left, rfl⟩, ⟨c, _, extra, ⟨ys, right, rfl⟩, rfl⟩, by rw [List.length_append]; omega⟩

/-- info: 'Anna.Deferred.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand

end Anna.Deferred

import Helly.Alma.MapEqualityModel

open Aeneas Aeneas.Std Result

namespace Minerva.Verification.Helly.Alma.MapEquality

variable {K V A : Type}

theorem entries_eq [DecidableEq K] [DecidableEq V]
    (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (keyLaw : ∀ a b, keys.eq a b = ok (decide (a = b)))
    (valueLaw : ∀ a b, values.eq a b = ok (decide (a = b)))
    (left right : List (K × V)) :
    _root_.Helly.Alma.MapEquality.entries keys values left right = ok (decide (left = right)) := by
  induction left generalizing right with
  | nil => cases right <;> simp [_root_.Helly.Alma.MapEquality.entries]
  | cons pair rest ih =>
    cases pair with
    | mk key value =>
      cases right with
      | nil => simp [_root_.Helly.Alma.MapEquality.entries]
      | cons pair otherRest =>
        cases pair with
        | mk otherKey otherValue =>
          by_cases sameKey : key = otherKey <;>
            by_cases sameValue : value = otherValue <;>
              simp [_root_.Helly.Alma.MapEquality.entries, keyLaw, valueLaw, sameKey, sameValue, ih]

theorem compare_eq [DecidableEq K] [DecidableEq V]
    (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (keyLaw : ∀ a b, keys.eq a b = ok (decide (a = b)))
    (valueLaw : ∀ a b, values.eq a b = ok (decide (a = b)))
    (left right : alloc.collections.btree.map.BTreeMap K V A) :
    _root_.Helly.Alma.MapEquality.compare keys values left right = ok (decide (left.entries = right.entries)) := by
  unfold _root_.Helly.Alma.MapEquality.compare
  split
  · exact entries_eq keys values keyLaw valueLaw _ _
  · rename_i different
    have unequal : left.entries ≠ right.entries := fun equal => different (congrArg List.length equal)
    simp [unequal]

/-- Length refusal does not invoke a possibly partial equality method. -/
theorem different_lengths (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (left right : alloc.collections.btree.map.BTreeMap K V A)
    (different : left.entries.length ≠ right.entries.length) :
    _root_.Helly.Alma.MapEquality.compare keys values left right = ok false := by
  simp [_root_.Helly.Alma.MapEquality.compare, different]

/-- A key mismatch skips its value and the entire suffix. -/
theorem different_key (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (key otherKey : K) (value otherValue : V) (rest otherRest : List (K × V))
    (different : keys.eq key otherKey = ok false) :
    _root_.Helly.Alma.MapEquality.entries keys values ((key, value) :: rest) ((otherKey, otherValue) :: otherRest) = ok false := by
  simp [_root_.Helly.Alma.MapEquality.entries, different]

/-- Equal-length comparison retains a key method's divergence. -/
theorem key_divergence (keys : core.cmp.PartialEq K K) (values : core.cmp.PartialEq V V)
    (key otherKey : K) (value otherValue : V)
    (diverges : keys.eq key otherKey = .div) :
    _root_.Helly.Alma.MapEquality.compare (A := A) keys values ⟨[(key, value)]⟩ ⟨[(otherKey, otherValue)]⟩ = .div := by
  simp [_root_.Helly.Alma.MapEquality.compare, _root_.Helly.Alma.MapEquality.entries, diverges]

end Minerva.Verification.Helly.Alma.MapEquality

/-- info: 'Minerva.Verification.Helly.Alma.MapEquality.entries_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.MapEquality.entries_eq
/-- info: 'Minerva.Verification.Helly.Alma.MapEquality.compare_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.MapEquality.compare_eq
/-- info: 'Minerva.Verification.Helly.Alma.MapEquality.different_lengths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.MapEquality.different_lengths
/-- info: 'Minerva.Verification.Helly.Alma.MapEquality.different_key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.MapEquality.different_key
/-- info: 'Minerva.Verification.Helly.Alma.MapEquality.key_divergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.MapEquality.key_divergence

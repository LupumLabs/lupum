import Anna.Headers

/-! Consuming a valid selector narrows the budget and leaves an
    untrimmed suffix. A success adds the selector width exactly once. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix Anna.Paths Anna.Search Anna.Budgets Anna.Records

namespace Anna.Selectors

def Raised (n : Nat) (body total : Size) : Prop :=
  total.min.val = n + body.min.val ∧ total.max.val = n + body.max.val

theorem narrow {body total budget : Size} {n : Std.Usize} (bounds : Raised n.val body total)
    (low : total.min.val ≤ budget.min.val) (ord : budget.min.val ≤ budget.max.val)
    (high : budget.max.val ≤ total.max.val) :
    ∃ room, budget.after n = ok room ∧ body.min.val ≤ room.min.val ∧
      room.min.val ≤ room.max.val ∧ room.max.val ≤ body.max.val ∧
      ∀ k, Contains room k ↔ Contains budget (n.val + k) := by
  obtain ⟨l, r⟩ := bounds
  obtain ⟨room, run, order, eq⟩ := after_exact budget n (by omega) ord
  have a := (eq _).mp ⟨le_rfl, order⟩
  have b := (eq _).mp ⟨order, le_rfl⟩
  unfold Contains at a b
  exact ⟨room, run, by omega, order, by omega, eq⟩

/-- info: 'Anna.Selectors.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms narrow

def Moved (n : Std.Usize) (out : Result Read) : Read → Prop
  | .Ok k => out = (do let m ← n + k; ok (.Ok m))
  | .Err e => out = ok (.Err e)

/-- The input has already fixed the selector. Other selectors are
    irrelevant because every whole value includes a full selector. -/
theorem after_head {n : Std.Usize} {input : Slice Std.U8} {head rest : Bytes}
    {full body : Language} {out : Result Read} {r : Read}
    (split : input.val = head ++ rest) (width : head.length = n.val)
    (long : ∀ xs, full xs → head.length ≤ xs.length)
    (agree : ∀ ys, full (head ++ ys) ↔ body ys)
    (read : Reads body rest r) (run : Moved n out r) :
    ∃ result, out = ok result ∧ Reads full input.val result := by
  cases r with
  | Ok k =>
    obtain ⟨xs, good, pre, len⟩ := read
    have seen : head ++ xs <+: input.val := split.symm ▸ append_left head pre
    have size : (head ++ xs).length = n.val + k.val := by rw [List.length_append, width, len]
    obtain ⟨m, add, val⟩ := spec_imp_exists (UScalar.add_spec (x := n) (y := k) (by
      rw [UScalar.max_USize_eq, ← size]; exact seen.length_le.trans input.length_ineq))
    simp only [Moved, add, bind_tc_ok] at run
    exact ⟨.Ok m, run, _, (agree xs).mpr good, seen, size.trans val.symm⟩
  | Err e =>
    refine ⟨.Err e, run, ?_⟩
    rw [split]
    cases e with
    | Cut =>
      obtain ⟨xs, good, pre, short⟩ := read
      exact ⟨_, (agree xs).mpr good, append_left _ pre, by simp [short]⟩
    | Foreign =>
      constructor
      · rintro ⟨_, valid, tail, rfl⟩
        rw [List.append_assoc] at valid
        exact read.1 ⟨_, (agree _).mp valid, tail, rfl⟩
      · rintro ⟨xs, valid, pre⟩
        obtain ⟨part, rfl⟩ := List.prefix_of_prefix_length_le
          (List.prefix_append head rest) pre (long xs valid)
        have sub := pre.drop head.length
        rw [List.drop_left, List.drop_left] at sub
        exact read.2 ⟨_, (agree _).mp valid, sub⟩

/-- info: 'Anna.Selectors.after_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_head

end Anna.Selectors

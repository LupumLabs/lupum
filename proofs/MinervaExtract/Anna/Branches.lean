import Anna.Routes

/-! Tagged case lookup over the child path counts in declaration order. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.paths anna.prefix Anna.Routes

namespace Anna.Branches

abbrev Cases (S : Type) := List (Std.U8 × S)
abbrev Answer (S : Type) := core.result.Result (Std.U8 × S × Std.U32) Stop

def Counts {S : Type} (ops : Scan S) (xs : Cases S) (ns : List Std.U32) :=
  List.Forall₂ (fun pair n => ops.path_count pair.2 = ok n) xs ns

private def result {S : Type} (xs : Cases S) : Option (Nat × Std.U32) → Answer S
  | none => .Err .Foreign
  | some (i, child) =>
    match xs[i]? with
    | some (tag, value) => .Ok (tag, value, child)
    | none => .Err .Foreign

private theorem tail {S : Type} (x : Std.U8 × S) (xs : Cases S) (a : Option (Nat × Std.U32)) :
    result (x :: xs) (a.map fun (k, d) => (k+1, d)) = result xs a := by
  rcases a with _ | ⟨i, d⟩ <;> simp [result]

private theorem lookup {S : Type} {ops : Scan S} {xs : Slice (Std.U8 × S)} {ns : List Std.U32}
    (counts : Counts ops xs.val ns) {p : Std.U32} {a : Option (Nat × Std.U32)}
    (route : Routes.branch ns p = ok a) :
    anna.paths.branch ops xs p = ok (result xs.val a) := by
  let inv := fun s : Std.U32 × Std.Usize =>
    let (q, i) := s
    i.val ≤ xs.val.length ∧ ∃ ms b, Counts ops (xs.val.drop i.val) ms ∧
      Routes.branch ms q = ok b ∧ result (xs.val.drop i.val) b = result xs.val a
  suffices run : anna.paths.branch ops xs p ⦃ r => r = result xs.val a ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists run
    exact eq
  unfold anna.paths.branch branch_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => xs.val.length - s.2.val)
  · rintro ⟨q, i⟩ ⟨le, ms, b, rows, step, eq⟩
    simp only [branch_loop.body]
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by simpa using more
      obtain ⟨⟨tag, value⟩, at_, row⟩ := spec_imp_exists (xs.index_usize_spec i lt)
      rw [List.drop_eq_getElem_cons lt, ← row] at rows eq
      cases rows with
      | @cons _ n _ rest count next =>
        simp only [more, ite_true, at_, bind_tc_ok]
        conv => lhs; whnf
        simp only [count]
        by_cases inBlock : q < n
        · simp [Routes.branch, anna.paths.route, inBlock] at step
          subst b
          simp only [anna.paths.route, inBlock, ite_true, bind_tc_ok, spec_ok]
          simpa [result] using eq
        · have past : n.val ≤ q.val := by rw [UScalar.lt_equiv] at inBlock; omega
          obtain ⟨rem, sub, _, _⟩ := spec_imp_exists
            (UScalar.sub_spec (x := q) (y := n) past)
          obtain ⟨c, r, _⟩ := branch_exact rest rem
          simp only [Routes.branch, anna.paths.route, inBlock, ite_false, sub, r, bind_tc_ok,
            Result.ok.injEq] at step
          subst b
          rw [tail] at eq
          obtain ⟨j, inc, val⟩ := spec_imp_exists
            (UScalar.add_spec (x := i) (y := 1#usize) (by
              rw [UScalar.max_USize_eq]; exact lt.trans_le xs.length_ineq))
          have succ : j.val = i.val + 1 := by simpa using val
          simp only [anna.paths.route, inBlock, ite_false, sub, inc, bind_tc_ok, spec_ok]
          exact ⟨⟨by omega, rest, c, by rw [succ]; exact next, r, by rw [succ]; exact eq⟩, by omega⟩
    · have last : i.val = xs.val.length := by
        have : xs.val.length ≤ i.val := by simpa using more
        omega
      rw [last, List.drop_length] at rows eq
      cases rows
      simp [Routes.branch] at step
      subst b
      simp only [more, ite_false, spec_ok]
      exact eq
  · exact ⟨by simp, ns, a, by simpa using counts, route, by simp⟩

/-- An in-range digit picks the same value for the size, read and writer passes. -/
theorem found {S : Type} {ops : Scan S} {xs : Slice (Std.U8 × S)} {ns : List Std.U32}
    (counts : Counts ops xs.val ns) {p child n : Std.U32} {i : Nat} {tag : Std.U8} {value : S}
    (item : xs.val[i]? = some (tag, value)) (count : ns[i]? = some n)
    (digit : child.val < n.val) (index : p.val = total (ns.take i) + child.val) :
    anna.paths.branch ops xs p = ok (.Ok (tag, value, child)) := by
  obtain ⟨a, run, _, hit⟩ := branch_exact ns p
  rw [(hit i child).mpr ⟨n, count, digit, index⟩] at run
  simpa [result, item] using lookup counts run

/-- info: 'Anna.Branches.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms found

theorem outside {S : Type} {ops : Scan S} {xs : Slice (Std.U8 × S)} {ns : List Std.U32}
    (counts : Counts ops xs.val ns) {p : Std.U32} (past : total ns ≤ p.val) :
    anna.paths.branch ops xs p = ok (.Err .Foreign) := by
  obtain ⟨a, run, miss, _⟩ := branch_exact ns p
  rw [miss.mpr past] at run
  exact lookup counts run

/-- info: 'Anna.Branches.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outside

end Anna.Branches

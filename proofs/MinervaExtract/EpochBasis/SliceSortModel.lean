/- Functional sorting preserves the entire slice. Comparison traces and allocation are not modeled. -/
import Aeneas
import Mathlib.Data.List.Sort

open Aeneas Aeneas.Std Result

namespace MinervaExtract.SliceSort

def insert (cmp : T → T → Result Ordering) (value : T) :
    (values : List T) → Result { out : List T // out.Perm (value :: values) }
  | [] => ok ⟨[value], .refl _⟩
  | held :: rest => do
      let ordering ← cmp value held
      match ordering with
      | .gt =>
          let out ← insert cmp value rest
          ok ⟨held :: out.val, (out.property.cons held).trans (.swap _ _ _)⟩
      | _ => ok ⟨value :: held :: rest, .refl _⟩

def sort (cmp : T → T → Result Ordering) :
    (values : List T) → Result { out : List T // out.Perm values }
  | [] => ok ⟨[], .refl _⟩
  | value :: rest => do
      let tail ← sort cmp rest
      let out ← insert cmp value tail.val
      ok ⟨out.val, out.property.trans (tail.property.cons value)⟩

end MinervaExtract.SliceSort

@[rust_fun "core::slice::{[@T]}::sort_unstable"]
def core.slice.Slice.sort_unstable {T : Type} (ord : core.cmp.Ord T)
    (values : Slice T) : Result (Slice T) := do
  let out ← MinervaExtract.SliceSort.sort ord.cmp values.val
  ok ⟨out.val, by rw [out.property.length_eq]; exact values.property⟩

namespace MinervaExtract.SliceSort

private theorem insert_exact (cmp : T → T → Ordering) (value : T) (values : List T) :
    insert (fun left right => ok (cmp left right)) value values
      ⦃ out => out.val = values.orderedInsert (fun left right => cmp left right ≠ .gt) value ⦄ := by
  induction values with
  | nil => rfl
  | cons held rest ih =>
      obtain ⟨out, returned, exact⟩ := WP.spec_imp_exists ih
      cases order : cmp value held <;>
        simp [insert, order, returned, exact, List.orderedInsert]

theorem sort_exact (cmp : T → T → Ordering) (values : List T) :
    sort (fun left right => ok (cmp left right)) values
      ⦃ out => out.val = values.insertionSort (fun left right => cmp left right ≠ .gt) ⦄ := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      obtain ⟨tail, returned, exact⟩ := WP.spec_imp_exists ih
      obtain ⟨out, inserted, result⟩ := WP.spec_imp_exists (insert_exact cmp value tail.val)
      simp [sort, returned, inserted, result, exact]

theorem sort_unstable_exact {T : Type} (ord : core.cmp.Ord T)
    (cmp : T → T → Ordering) (total : ∀ left right, ord.cmp left right = ok (cmp left right))
    (values : Slice T) :
    core.slice.Slice.sort_unstable ord values
      ⦃ out => out.val = values.val.insertionSort (fun left right => cmp left right ≠ .gt) ⦄ := by
  have comparison : ord.cmp = fun left right => ok (cmp left right) :=
    funext (fun left => funext (total left))
  obtain ⟨out, returned, exact⟩ := WP.spec_imp_exists (sort_exact cmp values.val)
  simp only [core.slice.Slice.sort_unstable, comparison, returned, bind_tc_ok, WP.spec_ok]
  exact exact

theorem sort_unstable_perm {T : Type} (ord : core.cmp.Ord T)
    (values out : Slice T) (accepted : core.slice.Slice.sort_unstable ord values = ok out) :
    out.val.Perm values.val := by
  unfold core.slice.Slice.sort_unstable at accepted
  cases sorted : sort ord.cmp values.val with
  | ok result =>
      simp only [sorted, bind_tc_ok, ok.injEq] at accepted
      cases accepted
      exact result.property
  | fail error => simp [sorted] at accepted
  | div => simp [sorted] at accepted

end MinervaExtract.SliceSort

/-- info: 'MinervaExtract.SliceSort.sort_unstable_perm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.SliceSort.sort_unstable_perm

/-- info: 'MinervaExtract.SliceSort.sort_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceSort.sort_exact
/-- info: 'MinervaExtract.SliceSort.sort_unstable_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.SliceSort.sort_unstable_exact

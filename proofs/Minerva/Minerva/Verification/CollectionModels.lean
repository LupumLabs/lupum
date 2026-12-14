import CollectionModel
import OptionModel
import SliceModel

/-!
Laws of the executable library models used by extracted guard analysis.
These establish model behavior, not adequacy of Rust's collection implementation.
-/

namespace Minerva.Verification.CollectionModels

open Aeneas Aeneas.Std Result WP
open MinervaExtract.CollectionModel MinervaExtract.SliceModel

variable {T F : Type}

theorem prefix_exact [DecidableEq T] (equal : core.cmp.PartialEq T T)
    (exact : ∀ a b, equal.eq a b = ok (decide (a = b))) (xs ys : List T) :
    isPrefix equal xs ys = ok (decide (xs <+: ys)) := by
  induction xs generalizing ys with
  | nil => simp [isPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [isPrefix]
    | cons y ys =>
      simp only [isPrefix, exact, bind_tc_ok, List.cons_prefix_cons]
      by_cases h : x = y <;> simp [h, ih]

theorem startsWith_exact [DecidableEq T] (equal : core.cmp.PartialEq T T)
    (exact : ∀ a b, equal.eq a b = ok (decide (a = b))) (value needle : Slice T) :
    core.slice.Slice.starts_with equal value needle =
      ok (decide (needle.val <+: value.val)) := by
  unfold core.slice.Slice.starts_with
  split
  · exact prefix_exact equal exact _ _
  · rename_i tooLong
    have absent : ¬ needle.val <+: value.val := fun h => tooLong h.length_le
    simp [absent]

/-- A short haystack skips even a failing or divergent equality implementation. -/
theorem startsWith_short (equal : core.cmp.PartialEq T T) (value needle : Slice T)
    (short : value.val.length < needle.val.length) :
    core.slice.Slice.starts_with equal value needle = ok false := by
  simp [core.slice.Slice.starts_with, Nat.not_le_of_lt short]

theorem compareLists_commonPrefix (ord : core.cmp.Ord T)
    (reflexive : ∀ x, ord.cmp x x = ok .eq) (isPrefix left right : List T) :
    compareLists ord (isPrefix ++ left) (isPrefix ++ right) = compareLists ord left right := by
  induction isPrefix with
  | nil => rfl
  | cons x xs ih => simp [compareLists, reflexive, ih]

/-- Once a differing pair is found, no tail comparison is evaluated. -/
theorem compareLists_different (ord : core.cmp.Ord T) (x y : T) (xs ys : List T)
    (order : Ordering) (different : order ≠ .eq) (compared : ord.cmp x y = ok order) :
    compareLists ord (x :: xs) (y :: ys) = ok order := by
  cases order <;> simp_all [compareLists]

theorem compareLists_failure (ord : core.cmp.Ord T) (x y : T) (xs ys : List T)
    (error : Error) (failed : ord.cmp x y = fail error) :
    compareLists ord (x :: xs) (y :: ys) = fail error := by
  simp [compareLists, failed]

theorem retainList_filter (call : core.ops.function.FnMut F T Bool) (keep : T → Bool)
    (exact : ∀ state x, ∃ next, call.call_mut state x = ok (keep x, next))
    (xs : List T) (state : F) :
    MinervaExtract.retainList call xs state =
      ok ⟨xs.filter keep, List.length_filter_le _ _⟩ := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨next, called⟩ := exact state x
    simp only [MinervaExtract.retainList, called, bind_tc_ok, ih]
    cases kept : keep x <;> simp [kept]

/-- Successful retention only deletes entries, even with a stateful predicate. -/
theorem retainList_sublist (call : core.ops.function.FnMut F T Bool)
    (xs : List T) (state : F)
    (out : { ys : List T // ys.length ≤ xs.length })
    (returned : MinervaExtract.retainList call xs state = ok out) :
    out.val.Sublist xs := by
  induction xs generalizing state with
  | nil =>
    simp only [MinervaExtract.retainList, Result.ok.injEq] at returned
    cases returned
    exact List.Sublist.refl _
  | cons x xs ih =>
    cases called : call.call_mut state x with
    | fail e => simp [MinervaExtract.retainList, called] at returned
    | div => simp [MinervaExtract.retainList, called] at returned
    | ok step =>
      rcases step with ⟨keep, next⟩
      cases retained : MinervaExtract.retainList call xs next with
      | fail e => simp [MinervaExtract.retainList, called, retained] at returned
      | div => simp [MinervaExtract.retainList, called, retained] at returned
      | ok tail =>
        have sub := ih next tail retained
        cases keep <;> simp [MinervaExtract.retainList, called, retained] at returned
        · cases returned
          exact sub.cons x
        · cases returned
          exact sub.cons_cons x

theorem listEq_exact [DecidableEq T] (eq : core.cmp.PartialEq T T)
    (sound : ∀ a b, eq.eq a b = ok (decide (a = b))) (xs ys : List T) :
    listEq eq xs ys = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listEq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEq]
    | cons y ys =>
      simp only [listEq, sound, bind_tc_ok]
      by_cases h : x = y <;> simp [h, ih]

theorem vecEq_exact [DecidableEq T] (eq : core.cmp.PartialEq T T)
    (sound : ∀ a b, eq.eq a b = ok (decide (a = b))) (xs ys : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq eq xs ys = ok (decide (xs.val = ys.val)) := by
  have aux (xs ys : List T) (size : xs.length = ys.length) :
      List.allM (fun (x,y) => eq.eq x y) (xs.zip ys) = ok (decide (xs = ys)) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [pure]
    | cons x xs ih =>
      cases ys with
      | nil => simp_all
      | cons y ys =>
        simp only [List.zip_cons_cons, List.allM_cons, sound, bind_tc_ok]
        by_cases h : x = y <;> simp_all [pure]
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rename_i same
    exact aux _ _ same
  · rename_i different
    have neq : xs.val ≠ ys.val := by intro h; exact different (congrArg List.length h)
    simp [neq]

theorem optionEq_exact [DecidableEq T] (eq : core.cmp.PartialEq T T)
    (sound : ∀ a b, eq.eq a b = ok (decide (a = b))) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, sound]

theorem vecClone_exact (clone : core.clone.Clone T)
    (sound : ∀ x, clone.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone clone v = ok v := by
  obtain ⟨out, returned, same⟩ := spec_imp_exists (Slice.clone_spec (s := v) (by intro x _; exact sound x))
  cases same
  exact returned

theorem optionCmp_total (ord : core.cmp.Ord T)
    (sound : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .eq ↔ a = b)) (a b : Option T) :
    ∃ o, core.option.Option.Insts.CoreCmpOrd.cmp ord a b = ok o ∧ (o = .eq ↔ a = b) := by
  cases a <;> cases b
  · exact ⟨.eq, rfl, by simp⟩
  · exact ⟨.lt, rfl, by simp⟩
  · exact ⟨.gt, rfl, by simp⟩
  · obtain ⟨o, returned, reflect⟩ := sound _ _
    exact ⟨o, returned, by simpa using reflect⟩

theorem compareLists_total (ord : core.cmp.Ord T)
    (sound : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .eq ↔ a = b)) (xs ys : List T) :
    ∃ o, compareLists ord xs ys = ok o ∧ (o = .eq ↔ xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareLists]
    | cons y ys =>
      obtain ⟨o, returned, reflect⟩ := sound x y
      simp only [compareLists, returned, bind_tc_ok]
      cases o with
      | lt => exact ⟨.lt, rfl, by simp_all⟩
      | gt => exact ⟨.gt, rfl, by simp_all⟩
      | eq =>
        have same := reflect.mp rfl
        subst y
        obtain ⟨o, returned, reflect⟩ := ih ys
        exact ⟨o, returned, by simpa using reflect⟩

theorem insertSet_members (ord : core.cmp.Ord T)
    (sound : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .eq ↔ a = b)) (x : T) (xs : List T) :
    ∃ added ys, insertSet ord x xs = ok (added, ys) ∧
      ∀ q, q ∈ ys ↔ q = x ∨ q ∈ xs := by
  induction xs with
  | nil => exact ⟨true, [x], rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨o, returned, reflect⟩ := sound x y
    simp only [insertSet, returned, bind_tc_ok]
    cases o with
    | lt => exact ⟨true, x :: y :: ys, rfl, by simp⟩
    | eq =>
      have same := reflect.mp rfl
      subst y
      exact ⟨false, x :: ys, rfl, by simp⟩
    | gt =>
      obtain ⟨added, out, returned, member⟩ := ih
      exact ⟨added, y :: out, by simp [returned], by simp [member, or_left_comm]⟩

def mapBefore {T : Type} (f : Nat → T → T) (xs : List T) (n : Nat) : List T :=
  xs.mapIdx fun i x => if i < n then f i x else x

theorem mapBefore_step {T : Type} (f : Nat → T → T) (xs : List T)
    (n : Nat) (within : n < xs.length) :
    mapBefore f xs (n + 1) = (mapBefore f xs n).set n (f n xs[n]) := by
  apply List.ext_getElem
  · simp [mapBefore]
  · intro i left right
    simp only [mapBefore, List.getElem_mapIdx, List.getElem_set]
    by_cases same : n = i
    · subst i
      simp
    · have boundary : (i < n + 1) ↔ (i < n) := by omega
      simp [same, boundary]

theorem mapBefore_done {T : Type} (f : Nat → T → T) (xs : List T)
    (n : Nat) (done : xs.length ≤ n) : mapBefore f xs n = xs.mapIdx f := by
  apply List.ext_getElem
  · simp [mapBefore]
  · intro i left right
    have within : i < n := by simp only [mapBefore, List.length_mapIdx] at left; omega
    simp [mapBefore, within]

/-- The next predicate call receives the previous call's returned state. -/
private def alternate : core.ops.function.FnMut Bool Nat Bool where
  FnOnceInst := { call_once := fun state _ => ok state }
  call_mut state _ := ok (state, !state)

example : MinervaExtract.retainList alternate [10, 20, 30, 40] true =
    ok ⟨[10, 30], by decide⟩ := rfl

private def asymmetric : core.cmp.PartialEq Nat Nat where
  eq x y := ok (decide (x < y))

/-- Pins the argument direction even when a supplied comparator is not symmetric. -/
example : core.slice.Slice.starts_with asymmetric
    ⟨[2, 3], by scalar_tac⟩ ⟨[1], by scalar_tac⟩ = ok true := rfl

private def failing : core.cmp.PartialEq Nat Nat where
  eq _ _ := fail .panic

example : core.slice.Slice.starts_with failing
    ⟨[1], by scalar_tac⟩ ⟨[1, 2], by scalar_tac⟩ = ok false := rfl

example : core.slice.Slice.starts_with failing
    ⟨[1, 2], by scalar_tac⟩ ⟨[1], by scalar_tac⟩ = fail .panic := rfl

end Minerva.Verification.CollectionModels

/-- info: 'Minerva.Verification.CollectionModels.prefix_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.prefix_exact

/-- info: 'Minerva.Verification.CollectionModels.startsWith_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.startsWith_exact

/-- info: 'Minerva.Verification.CollectionModels.startsWith_short' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.startsWith_short

/-- info: 'Minerva.Verification.CollectionModels.compareLists_commonPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.compareLists_commonPrefix

/-- info: 'Minerva.Verification.CollectionModels.compareLists_different' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.compareLists_different

/-- info: 'Minerva.Verification.CollectionModels.compareLists_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.compareLists_failure

/-- info: 'Minerva.Verification.CollectionModels.retainList_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.retainList_filter

/-- info: 'Minerva.Verification.CollectionModels.retainList_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.retainList_sublist

/-- info: 'Minerva.Verification.CollectionModels.listEq_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.listEq_exact

/-- info: 'Minerva.Verification.CollectionModels.vecEq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.vecEq_exact

/-- info: 'Minerva.Verification.CollectionModels.optionEq_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.optionEq_exact

/-- info: 'Minerva.Verification.CollectionModels.vecClone_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.vecClone_exact

/-- info: 'Minerva.Verification.CollectionModels.optionCmp_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.optionCmp_total

/-- info: 'Minerva.Verification.CollectionModels.compareLists_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.compareLists_total

/-- info: 'Minerva.Verification.CollectionModels.insertSet_members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.insertSet_members

/-- info: 'Minerva.Verification.CollectionModels.mapBefore_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.mapBefore_step

/-- info: 'Minerva.Verification.CollectionModels.mapBefore_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CollectionModels.mapBefore_done

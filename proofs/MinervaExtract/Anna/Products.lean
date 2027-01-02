import Anna.Leaves

/-! Record paths vary the first field fastest. In addition to the field
    certificates, the proof needs the driver's delegations, matching
    size sums and path product, and a total maximum that fits a slice. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open core.result.Result.Insts
open anna.wire anna.paths anna.prefix
open Anna.Paths Anna.Nodes Anna.Search Anna.Records Anna.Budgets

namespace Anna.Products

inductive Chain {S : Type} (valid : Description S) : List S → Layout → Size → Nat → Prop where
  | empty : Chain valid [] (.field (Leaves.opaqueBytes 0)) (fixed 0#usize) 1
  | cons {f : S} {fs : List S} {a b : Layout} {head tail total : Size}
      {count : Std.U32} {rest : Nat}
      (first : valid f a head count) (later : Chain valid fs b tail rest)
      (lo : total.min.val = head.min.val + tail.min.val)
      (hi : total.max.val = head.max.val + tail.max.val) :
      Chain valid (f :: fs) (.seq a b count.val) total (count.val * rest)

theorem properties {S : Type} {ops : Scan S} {fs : List S} {l : Layout}
    {total : Size} {n : Nat} (fields : Chain (Certified ops) fs l total n) :
    0 < n ∧ total.min.val ≤ total.max.val ∧
      ∀ p xs, Encodes l true p xs → p < n := by
  induction fields with
  | empty =>
    refine ⟨by decide, le_rfl, ?_⟩
    intro p xs h
    rw [Encodes] at h
    omega
  | @cons f fs a b head tail total count rest first later lo hi ih =>
    obtain ⟨pos, ord, complete⟩ := ih
    have bound := first.bounded.1
    refine ⟨Nat.mul_pos first.positive pos, by omega, ?_⟩
    rintro p xs ⟨i, j, x, y, rfl, _, left, right⟩
    have small := first.complete i x left
    have high := Nat.mul_le_mul_left count.val (show j + 1 ≤ rest from complete j y right)
    rw [Nat.mul_succ] at high
    omega

/-- info: 'Anna.Products.properties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms properties

private theorem language {S : Type} {ops : Scan S} {f : S} {a : Layout} {head : Size}
    {count : Std.U32} (first : Certified ops f a head count) (b : Layout)
    (pass : Pass) {p d q : Nat} (index : p = d + count.val * q)
    (unique : ∀ i j, i < count.val → p = i + count.val * j → i = d ∧ j = q) :
    Encodes (.seq a b count.val) (checks pass) p =
      Cat (Encodes a (checks pass) d) (Encodes b (checks pass) q) := by
  funext xs
  apply propext
  rw [Encodes]
  constructor
  · rintro ⟨i, j, x, y, eq, same, left, right⟩
    have small : i < count.val := by
      cases pass with
      | Verify => exact first.complete _ _ left
      | Locate =>
        obtain ⟨z, valid, _⟩ := fill a i x left
        exact first.complete _ z valid
    obtain ⟨rfl, rfl⟩ := unique i j small eq
    exact ⟨x, y, same, left, right⟩
  · rintro ⟨x, y, same, left, right⟩
    exact ⟨d, q, x, y, index, same, left, right⟩

private theorem plan {S : Type} {ops : Scan S} {fs : List S} {l : Layout}
    {total : Size} {n : Nat} (fields : Chain (Certified ops) fs l total n)
    (fits : total.max.val ≤ Routes.sliceMax.val) (p : Std.U32) (bound : p.val < n) :
    ∃ size, total.min.val ≤ size.min.val ∧ size.max.val ≤ total.max.val ∧
      (n = 1 → size = total) ∧ ∀ pass, Row ops pass fs p size (Encodes l (checks pass) p.val) := by
  induction fields generalizing p with
  | empty =>
    refine ⟨fixed 0#usize, le_rfl, le_rfl, fun _ => rfl, ?_⟩
    intro pass
    have eq : Encodes (.field (Leaves.opaqueBytes 0)) (checks pass) p.val = fun xs => xs = [] := by
      funext xs
      simp [Encodes, Leaves.opaqueBytes, show p.val = 0 by omega]
    rw [eq]
    exact .empty p
  | @cons f fs a b head tail total count rest first later lo hi ih =>
    obtain ⟨d, q, _, digit, before, index, unique⟩ :=
      Routes.split_exact p count rest first.positive bound
    obtain ⟨s, run, ⟨low, high, one⟩, spans, read⟩ := first.path d digit
    obtain ⟨t, l, h, cache, rows⟩ := ih (by omega) q before
    have after_ := Records.spans (rows .Verify)
    obtain ⟨size, _, _, minEq, maxEq, _⟩ := Routes.plus_exact s t
      ⟨spans.1, by omega⟩ ⟨after_.1, by omega⟩ (by omega)
    refine ⟨size, by omega, by omega, ?_, ?_⟩
    · intro singleton
      have single := Nat.eq_one_of_mul_eq_one_right singleton
      have last := Nat.eq_one_of_mul_eq_one_left singleton
      rw [one single, cache last] at minEq maxEq
      exact interval_eq (by omega) (by omega)
    · intro pass
      rw [language first b pass index unique]
      exact .cons first.paths digit index run (pass_spans pass spans) (pass_free a d.val pass)
        (read pass) minEq maxEq (rows pass)

theorem certify {S : Type} {ops : Scan S} {s : S} {fields : Slice S}
    {l : Layout} {total : Size} {count : Std.U32}
    (view : View ops s (.Record fields) total count) (parts : Chain (Certified ops) fields.val l total count.val)
    (fits : total.max.val ≤ Routes.sliceMax.val) : Certified ops s l total count := by
  obtain ⟨pos, order, complete⟩ := properties parts
  refine ⟨view.paths, pos, ⟨order, fits⟩, complete, ?_⟩
  intro p bound
  obtain ⟨size, low, high, cached, rows⟩ := plan parts fits p bound
  obtain ⟨computed, spans⟩ := record_size (fields := fields) (rows .Verify) (high.trans fits)
  have sizeOn : Kind.size_on ops (.Record fields) total count p = ok (.Ok size) := by
    by_cases one : count = 1#u32
    · rw [cached (by rw [one]; rfl)]
      simp only [Kind.size_on, one, ite_true]
    · simp only [Kind.size_on, one, ite_false, computed]
  refine ⟨size, (view.sizes p).trans sizeOn, ⟨low, high, cached⟩, spans, ?_⟩
  intro pass budget input lower ordered upper
  have ok : Compatible budget size := ⟨ordered, lower.trans ordered, ordered.trans upper⟩
  rw [view.read]
  simp only [Kind.scan, sizeOn, bind_tc_ok, CoreOpsTry.branch]
  exact sequence_exact ops fields pass p size budget input _ (rows pass) ok

/-- info: 'Anna.Products.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certify

end Anna.Products

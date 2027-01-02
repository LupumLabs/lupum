import Anna.Wrapped
import Anna.Branches
import Anna.Prefixes

/-! A tag fixes the child layout. A path fixes one declaration-order
    block. For valid inputs those two selections must coincide. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.wire anna.paths anna.prefix
open Anna.Paths Anna.Nodes Anna.Search Anna.Records Anna.Selectors Anna.Branches

namespace Anna.Choices

abbrev Label := Std.U8 → Layout

def tags {S : Type} (xs : Cases S) := xs.map Prod.fst

def layout (keys : List Std.U8) (ns : List Std.U32) (child : Label) : Layout :=
  .select 1 (fun head => ∃ tag ∈ keys, head = [tag])
    (fun head => child (head.headD 0#u8))
    (fun head => Routes.total (ns.take (keys.idxOf (head.headD 0#u8))))

def Tagged (tag : Std.U8) (a : Language) : Language := fun xs => ∃ ys, xs = tag :: ys ∧ a ys

def Case {S : Type} (valid : Description S) (child : Label) (total : Size) (count : Std.U32)
    (x : Std.U8 × S) (n : Std.U32) : Prop :=
  ∃ size, valid x.2 (child x.1) size n ∧
    total.min.val ≤ 1 + size.min.val ∧ 1 + size.max.val ≤ total.max.val ∧
    (count.val = 1 → Raised 1 size total)

/-- The constructor checks distinct tags and sums the path counts.
    Its cached extrema enclose all children and are exact for a singleton. -/
structure Family {S : Type} (valid : Description S) (xs : Cases S) (child : Label) (ns : List Std.U32)
    (total : Size) (count : Std.U32) : Prop where
  unique : (tags xs).Nodup
  positive : 0 < count.val
  sum : count.val = Routes.total ns
  bounded : Routes.Bounded total
  cases : List.Forall₂ (Case valid child total count) xs ns

variable {S : Type} {ops : Scan S} {xs : Cases S} {child : Label} {ns : List Std.U32}
  {total : Size} {count : Std.U32}

theorem counts (f : Family (Certified ops) xs child ns total count) : Counts ops xs ns := by
  apply List.Forall₂.imp _ f.cases
  rintro pair n ⟨_, valid, _⟩
  exact valid.paths

/-- info: 'Anna.Choices.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counts

theorem inside {i : Nat} {n : Std.U32} (at_ : ns[i]? = some n) :
    Routes.total (ns.take i) + n.val ≤ Routes.total ns := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  have split : Routes.total ns = Routes.total (ns.take i) + Routes.total (ns.drop i) := by
    simp [Routes.total, ← List.sum_append]
  rw [List.drop_eq_getElem_cons lt, eq] at split
  have step : Routes.total (n :: ns.drop (i+1)) = n.val + Routes.total (ns.drop (i+1)) := by
    simp [Routes.total]
  omega

/-- info: 'Anna.Choices.inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inside

theorem denotes (keys : List Std.U8) (ns : List Std.U32) (child : Label)
    (v : Bool) (p : Nat) (ys : Bytes) :
    Encodes (layout keys ns child) v p ys ↔
      ∃ tag ∈ keys, ∃ k, p = Routes.total (ns.take (keys.idxOf tag)) + k ∧
        Tagged tag (Encodes (child tag) v k) ys := by
  simp only [layout, Encodes]
  constructor
  · rintro ⟨_, rest, k, _, ⟨tag, mem, rfl⟩, eq, rfl, good⟩
    exact ⟨tag, mem, k, eq, rest, rfl, good⟩
  · rintro ⟨tag, mem, k, eq, rest, rfl, good⟩
    exact ⟨[tag], rest, k, rfl, ⟨tag, mem, rfl⟩, eq, rfl, good⟩

/-- info: 'Anna.Choices.denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms denotes

private theorem ordinal (f : Family (Certified ops) xs child ns total count) {tag : Std.U8}
    (mem : tag ∈ tags xs) {v : Bool} {k : Nat} {ys : Bytes} (good : Encodes (child tag) v k ys) :
    ∃ n, ns[(tags xs).idxOf tag]? = some n ∧ k < n.val := by
  let i := (tags xs).idxOf tag
  have hit : i < (tags xs).length := List.idxOf_lt_length_iff.mpr mem
  have lt : i < xs.length := by simpa [tags] using hit
  have len : i < ns.length := f.cases.length_eq ▸ lt
  have eq : xs[i].1 = tag := by simpa only [tags, List.getElem_map] using (show (tags xs)[i] = tag from List.getElem_idxOf hit)
  obtain ⟨size, valid, _⟩ := f.cases.get lt len
  change Certified ops xs[i].2 (child xs[i].1) size ns[i] at valid
  rw [eq] at valid
  refine ⟨_, List.getElem?_eq_getElem len, ?_⟩
  cases v with
  | true => exact valid.complete _ _ good
  | false =>
    obtain ⟨zs, h, _⟩ := fill _ _ _ good
    exact valid.complete _ zs h

theorem complete (f : Family (Certified ops) xs child ns total count) (p : Nat) (ys : Bytes)
    (good : Encodes (layout (tags xs) ns child) true p ys) : p < count.val := by
  obtain ⟨tag, mem, k, rfl, rest, _, valid⟩ := (denotes _ _ _ _ _ _).mp good
  obtain ⟨n, item, digit⟩ := ordinal f mem valid
  rw [f.sum]
  exact (Nat.add_lt_add_left digit _).trans_le (inside item)

/-- info: 'Anna.Choices.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete

theorem language (f : Family (Certified ops) xs child ns total count) {i : Nat} {n d p : Std.U32}
    {tag : Std.U8} {s : S} (item : xs[i]? = some (tag, s)) (at_ : ns[i]? = some n)
    (digit : d.val < n.val) (index : p.val = Routes.total (ns.take i) + d.val) (v : Bool) :
    Encodes (layout (tags xs) ns child) v p.val = Tagged tag (Encodes (child tag) v d.val) := by
  have found : (tags xs)[i]? = some tag := by simp [tags, item]
  obtain ⟨lt, key⟩ := List.getElem?_eq_some_iff.mp found
  have pos : (tags xs).idxOf tag = i := key ▸ f.unique.idxOf_getElem i lt
  funext ys
  apply propext
  rw [denotes]
  constructor
  · rintro ⟨other, mem, k, eq, rest, rfl, valid⟩
    obtain ⟨m, row, small⟩ := ordinal f mem valid
    let j := U32.ofNatCore k (small.trans m.hBounds)
    have val : j.val = k := U32.ofNatCore_val_eq _
    obtain ⟨answer, _, _, hit⟩ := Routes.branch_exact ns p
    have first := (hit i d).mpr ⟨n, at_, digit, index⟩
    have second := (hit ((tags xs).idxOf other) j).mpr
      ⟨m, row, by rwa [val], by rwa [val]⟩
    obtain ⟨where_, same⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans second))
    have tagEq : tag = other := by
      rw [where_] at found
      have loc := List.idxOf_lt_length_iff.mpr mem
      rw [List.getElem?_eq_getElem loc, List.getElem_idxOf loc] at found
      exact (Option.some.inj found).symm
    subst other
    rw [same, val]
    exact ⟨rest, rfl, valid⟩
  · intro pair
    exact ⟨tag, List.mem_iff_getElem?.mpr ⟨i, found⟩, d.val, by rwa [pos], pair⟩

/-- info: 'Anna.Choices.language' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms language

end Anna.Choices

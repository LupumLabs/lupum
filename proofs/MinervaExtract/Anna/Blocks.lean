import Anna.Spread

/-! Reverse processing leaves declaration-order path offsets intact. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.paths
open Anna.Paths Anna.Construct Anna.Columns Anna.Choices Anna.Branches

namespace Anna.Blocks

/-- Width before the shared prefix (one tag or a frame header) is added. -/
def Add (h : Nat) (a : Routes.Attains) : Routes.Attains := fun p k =>
  ∃ n, a p n ∧ k = h + n

def Body (keys : List Std.U8) (ns : List Std.U32) (label : Label) : Routes.Attains :=
  fun p k => ∃ tag ∈ keys, ∃ j, p = Routes.total (ns.take (keys.idxOf tag)) + j ∧
    Widths (label tag) j k

theorem tagged (keys : List Std.U8) (ns : List Std.U32) (label : Label) :
    Widths (layout keys ns label) = Add 1 (Body keys ns label) := by
  funext p k
  apply propext
  constructor
  · rintro ⟨xs, value, rfl⟩
    obtain ⟨tag, mem, j, eq, ys, rfl, body⟩ := (denotes _ _ _ _ _ _).mp value
    exact ⟨_, ⟨tag, mem, j, eq, ys, body, rfl⟩, by simp [Nat.add_comm]⟩
  · rintro ⟨_, ⟨tag, mem, j, eq, ys, body, rfl⟩, rfl⟩
    exact ⟨tag :: ys, (denotes _ _ _ _ _ _).mpr ⟨tag, mem, j, eq, ys, rfl, body⟩,
      by simp [Nat.add_comm]⟩

/-- info: 'Anna.Blocks.tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged

theorem single (tag : Std.U8) (n : Std.U32) (label : Label) :
    Body [tag] [n] label = Widths (label tag) := by
  funext p k
  apply propext
  simp [Body, Routes.total]

/-- info: 'Anna.Blocks.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms single

structure Group {S : Type} (src : Source S) (d : Nat) (xs : Cases S)
    (ns : List Std.U32) (label : Label) (peak : Nat) : Prop where
  unique : (tags xs).Nodup
  rows : List.Forall₂ (fun pair n => ∃ size, Built src d pair.2 (label pair.1) size n ∧
    size.max.val ≤ peak) xs ns

variable {S : Type} {src : Source S} {d : Nat} {xs : Cases S} {ns : List Std.U32}
  {label : Label} {peak : Nat}

theorem group {total : Size} {count : Std.U32}
    (family : Family (Built src d) xs label ns total count) :
    Group src d xs ns label (total.max.val - 1) := by
  refine ⟨family.unique, List.Forall₂.imp ?_ family.cases⟩
  rintro pair n ⟨size, good, _, fit, _⟩
  exact ⟨size, good, by omega⟩

/-- info: 'Anna.Blocks.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms group

theorem positive (f : Group src d xs ns label peak) (ne : xs ≠ []) :
    0 < Routes.total ns := by
  cases f.rows with
  | nil => exact (ne rfl).elim
  | @cons _ n _ rest head _ =>
    obtain ⟨_, valid, _⟩ := head
    have pos := (certify valid).positive
    simp only [Routes.total, List.map_cons, List.sum_cons]
    omega

/-- info: 'Anna.Blocks.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms positive

theorem last {x : Std.U8 × S} (f : Group src d (xs ++ [x]) ns label peak) :
    ∃ ms n body, ns = ms ++ [n] ∧ Group src d xs ms label peak ∧
      Built src d x.2 (label x.1) body n ∧ body.max.val ≤ peak ∧ x.1 ∉ tags xs := by
  have unique : (tags xs ++ [x.1]).Nodup := by simpa [tags] using f.unique
  have fresh : x.1 ∉ tags xs :=
    fun h => (List.nodup_append.mp unique).2.2 x.1 h _ (List.mem_singleton_self _) rfl
  have rows := List.forall₂_reverse_iff.mpr f.rows
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rows
  cases ns using List.reverseRecOn with
  | nil => cases rows
  | append_singleton ms n =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rows
    cases rows with
    | cons item tail =>
      obtain ⟨body, valid, fit⟩ := item
      exact ⟨ms, n, body, rfl, ⟨unique.of_append_left, List.forall₂_reverse_iff.mp tail⟩,
        valid, fit, fresh⟩

/-- info: 'Anna.Blocks.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms last

private theorem before (f : Group src d xs ns label peak) {p k : Nat}
    (hit : Body (tags xs) ns label p k) : p < Routes.total ns := by
  obtain ⟨tag, mem, j, eq, ys, value, _⟩ := hit
  let i := (tags xs).idxOf tag
  have lt : i < (tags xs).length := List.idxOf_lt_length_iff.mpr mem
  have ix : i < xs.length := by simpa [tags] using lt
  have im : i < ns.length := f.rows.length_eq ▸ ix
  have same : xs[i].1 = tag := by
    simpa only [tags, List.getElem_map] using (show (tags xs)[i] = tag from List.getElem_idxOf lt)
  obtain ⟨size, valid, _⟩ := f.rows.get ix im
  have child : Built src d xs[i].2 (label tag) size ns[i] := by rw [← same]; exact valid
  have lo := (certify child).complete _ _ value
  have bound := inside (List.getElem?_eq_getElem im)
  change p = Routes.total (ns.take i) + j at eq
  omega

theorem append (f : Group src d xs ns label peak) {tag : Std.U8} (fresh : tag ∉ tags xs)
    (n : Std.U32) :
    Body (tags xs ++ [tag]) (ns ++ [n]) label =
      Routes.caseSizes (Routes.total ns) (Body (tags xs) ns label) (Widths (label tag)) := by
  have sizes : (tags xs).length = ns.length := by simpa [tags] using f.rows.length_eq
  have old (b : Std.U8) (mem : b ∈ tags xs) :
      (ns ++ [n]).take ((tags xs ++ [tag]).idxOf b) = ns.take ((tags xs).idxOf b) := by
    rw [List.idxOf_append_of_mem mem, List.take_append_of_le_length]
    exact (List.idxOf_lt_length_iff.mpr mem).le.trans_eq sizes
  have new : (ns ++ [n]).take ((tags xs ++ [tag]).idxOf tag) = ns := by
    rw [List.idxOf_append_of_notMem fresh, sizes]
    simp
  funext p k
  apply propext
  constructor
  · rintro ⟨b, mem, j, eq, hit⟩
    rcases List.mem_append.mp mem with prior | tail
    · rw [old b prior] at eq
      have left : Body (tags xs) ns label p k := ⟨b, prior, j, eq, hit⟩
      exact .inl ⟨before f left, left⟩
    · obtain rfl := List.mem_singleton.mp tail
      rw [new] at eq
      exact .inr ⟨_, eq, hit⟩
  · rintro (⟨_, b, mem, j, eq, hit⟩ | ⟨j, eq, hit⟩)
    · exact ⟨b, List.mem_append_left _ mem, j, by rw [old _ mem, eq], hit⟩
    · exact ⟨tag, by simp, j, by rw [new, eq], hit⟩

/-- info: 'Anna.Blocks.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms append

end Anna.Blocks

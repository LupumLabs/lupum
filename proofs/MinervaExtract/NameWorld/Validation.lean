import NameWorld.Funs
import MinervaOrder.NameConstraintTable

/-! Successful generated validation establishes a coherent, immutable table. -/

namespace NameWorld

open Aeneas Aeneas.Std Result ControlFlow WP
open name_world
open MinervaOrder.NameConstraints

abbrev Rows := Slice (alloc.vec.Vec name_world.Relation)
abbrev Checked (E : Type) := core.result.Result Unit E

def comparison : name_world.Relation → Comparison
  | .Undecided => .undecided
  | .Equal => .equal
  | .Distinct => .distinct

theorem relation_eq (a b : name_world.Relation) :
    name_world.Relation.Insts.CoreCmpPartialEqRelation.eq a b =
      ok (decide (comparison a = comparison b)) := by
  cases a <;> cases b <;> simp [name_world.Relation.Insts.CoreCmpPartialEqRelation.eq,
    comparison, name_world.Relation.read_discriminant]

theorem relation_ne (a b : name_world.Relation) :
    core.cmp.PartialEq.ne.trait_default name_world.Relation.Insts.CoreCmpPartialEqRelation a b =
      ok (decide (comparison a ≠ comparison b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    relation_eq]

theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

def Shape (rows : Rows) : Prop := ∀ i : Fin rows.val.length,
  rows.val[i.val].val.length = rows.val.length

def cell (rows : Rows) (shape : Shape rows) (a b : Fin rows.val.length) : Comparison :=
  comparison (rows.val[a.val].val[b.val]'(by rw [shape a]; exact b.isLt))

private theorem check_loop {E : Type} (n : Std.Usize) (P : ℕ → Prop)
    (test : Std.Usize → Result (Checked E))
    (body : Std.Usize → Result (ControlFlow Std.Usize (Checked E)))
    (body_eq : ∀ i, body i = do
      if i < n then do
        let result ← test i
        match result with
        | .Ok _ => do let next ← i + 1#usize; ok (cont next)
        | .Err e => ok (done (.Err e))
      else ok (done (.Ok ())))
    (checked : ∀ i, i.val < n.val →
      ∃ r, test i = ok r ∧ (r = .Ok () ↔ P i.val)) :
    ∃ r, loop body 0#usize = ok r ∧ (r = .Ok () ↔ ∀ j, j < n.val → P j) := by
  let inv := fun i : Std.Usize => i.val ≤ n.val ∧ ∀ j, j < i.val → P j
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => n.val - i.val)
  · intro i hi
    rcases hi with ⟨hi, prior⟩
    rw [body_eq]
    by_cases hlt : i.val < n.val
    · have hn : i < n := hlt
      simp only [hn, if_pos]
      obtain ⟨r, hr, hp⟩ := checked i hlt
      rw [hr]
      simp only [bind_tc_ok]
      cases r with
      | Err e =>
        simp only [spec_ok]
        constructor
        · intro h; cases h
        · intro h
          have := hp.mpr (h i.val hlt)
          cases this
      | Ok u =>
        cases u
        obtain ⟨next, hnext, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        rw [hnext]
        simp only [bind_tc_ok, spec_ok]
        have hv' : next.val = i.val + 1 := by simpa using hv
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases hj' : j < i.val
        · exact prior j hj'
        · have : j = i.val := by omega
          subst j
          exact hp.mp rfl
    · have hn : ¬i < n := hlt
      simp only [hn]
      exact ⟨fun _ j hj => prior j (by omega), fun _ => rfl⟩
  · exact ⟨by simp, by simp⟩

theorem check_shape (rows : Rows) :
    ∃ r, World.check_shape rows = ok r ∧ (r = .Ok () ↔ Shape rows) := by
  have result := check_loop (Slice.len rows)
    (fun j => ∀ h : j < rows.val.length, rows.val[j].val.length = rows.val.length)
    (fun i => do
      let v ← Slice.index_usize rows i
      if alloc.vec.Vec.len v != Slice.len rows then ok (.Err (WorldError.Shape i))
      else ok (.Ok ()))
    (World.check_shape_loop.body rows) ?_ ?_
  · obtain ⟨r, hr, h⟩ := result
    refine ⟨r, hr, h.trans ?_⟩
    simp only [Slice.len_val]
    constructor
    · intro h i; exact h i.val i.isLt i.isLt
    · intro h j hj _; exact h ⟨j, hj⟩
  · intro i
    simp only [World.check_shape_loop.body]
    split
    · simp only [bind_assoc]
      congr 1
      funext v
      split <;> rfl
    · rfl
  · intro i hi
    have hlt : i.val < rows.val.length := by simpa using hi
    rw [slice_index rows i hlt]
    simp only [bind_tc_ok]
    split
    · rename_i hne
      refine ⟨_, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro he
        have : alloc.vec.Vec.len rows.val[i.val] = Slice.len rows := by
          apply UScalar.eq_of_val_eq
          simpa using he hlt
        simp [this] at hne
    · rename_i he
      refine ⟨_, rfl, ?_⟩
      simp only [true_iff]
      intro _
      simpa using he

theorem equal_rows (rows : Rows) (shape : Shape rows) (left right : Std.Usize)
    (hl : left.val < rows.val.length) (hr : right.val < rows.val.length) :
    ∃ r, World.equal_rows rows left right = ok r ∧
      (r = .Ok () ↔ ∀ c, cell rows shape ⟨left.val, hl⟩ c = cell rows shape ⟨right.val, hr⟩ c) := by
  have result := check_loop (Slice.len rows)
    (fun j => ∀ hj : j < rows.val.length,
      cell rows shape ⟨left.val, hl⟩ ⟨j, hj⟩ = cell rows shape ⟨right.val, hr⟩ ⟨j, hj⟩)
    (fun k => do
      let v ← Slice.index_usize rows left
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name_world.Relation) v k
      let v' ← Slice.index_usize rows right
      let r' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name_world.Relation) v' k
      let b ← core.cmp.PartialEq.ne.trait_default name_world.Relation.Insts.CoreCmpPartialEqRelation r r'
      if b then ok (.Err (WorldError.Equality left right k)) else ok (.Ok ()))
    (World.equal_rows_loop.body rows left right) ?_ ?_
  · obtain ⟨r, hr', h⟩ := result
    refine ⟨r, hr', h.trans ?_⟩
    simp only [Slice.len_val]
    exact ⟨fun h c => h c.val c.isLt c.isLt, fun h j hj _ => h ⟨j, hj⟩⟩
  · intro k
    simp only [World.equal_rows_loop.body]
    split
    · simp only [bind_assoc, bind_eq_iff]
      intros
      split <;> rfl
    · rfl
  · intro k hk
    have hk' : k.val < rows.val.length := by simpa using hk
    have hkl : k.val < rows.val[left.val].val.length := by rw [shape ⟨_, hl⟩]; exact hk'
    have hkr : k.val < rows.val[right.val].val.length := by rw [shape ⟨_, hr⟩]; exact hk'
    simp only [slice_index rows left hl, slice_index rows right hr, bind_tc_ok,
      vec_index _ k hkl, vec_index _ k hkr, relation_ne]
    split
    · rename_i hne
      refine ⟨_, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro h
        have he := h hk'
        simp only [cell] at he
        simp [he] at hne
    · rename_i he
      refine ⟨_, rfl, ?_⟩
      simp only [true_iff]
      intro _
      simpa [cell] using he

def PairCoherent (rows : Rows) (shape : Shape rows) (i j : Fin rows.val.length) : Prop :=
  cell rows shape i j = cell rows shape j i ∧
    (cell rows shape i j = .equal → ∀ k, cell rows shape i k = cell rows shape j k)

def RowCoherent (rows : Rows) (shape : Shape rows) (i : Fin rows.val.length) : Prop :=
  cell rows shape i i = .equal ∧ ∀ j, PairCoherent rows shape i j

theorem check_pairs (rows : Rows) (shape : Shape rows) (i : Std.Usize)
    (hi : i.val < rows.val.length) :
    ∃ r, World.check_row_loop rows i 0#usize = ok r ∧
      (r = .Ok () ↔ ∀ j, PairCoherent rows shape ⟨i.val, hi⟩ j) := by
  have result := check_loop (Slice.len rows)
    (fun j => ∀ hj : j < rows.val.length, PairCoherent rows shape ⟨i.val, hi⟩ ⟨j, hj⟩)
    (fun j => do
      let v ← Slice.index_usize rows i
      let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name_world.Relation) v j
      let v' ← Slice.index_usize rows j
      let r' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name_world.Relation) v' i
      let b ← core.cmp.PartialEq.ne.trait_default name_world.Relation.Insts.CoreCmpPartialEqRelation r r'
      if b then ok (.Err (WorldError.Symmetry i j)) else do
        let r'' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice name_world.Relation) v j
        let b' ← name_world.Relation.Insts.CoreCmpPartialEqRelation.eq r'' .Equal
        if b' then World.equal_rows rows i j else ok (.Ok ()))
    (World.check_row_loop.body rows i) ?_ ?_
  · obtain ⟨r, hr, h⟩ := result
    refine ⟨r, hr, h.trans ?_⟩
    simp only [Slice.len_val]
    exact ⟨fun h c => h c.val c.isLt c.isLt, fun h j hj _ => h ⟨j, hj⟩⟩
  · intro j
    simp only [World.check_row_loop.body]
    split
    · simp only [bind_assoc, bind_eq_iff]
      intros
      split
      · rfl
      · simp only [bind_assoc, bind_eq_iff]
        intros
        split
        · simp only [bind_eq_iff]
          intro r _
          cases r <;> rfl
        · rfl
    · rfl
  · intro j hj
    have hj' : j.val < rows.val.length := by simpa using hj
    have hij : j.val < rows.val[i.val].val.length := by rw [shape ⟨_, hi⟩]; exact hj'
    have hji : i.val < rows.val[j.val].val.length := by rw [shape ⟨_, hj'⟩]; exact hi
    simp only [slice_index rows i hi, slice_index rows j hj', bind_tc_ok,
      vec_index _ j hij, vec_index _ i hji, relation_ne, relation_eq]
    split
    · rename_i hne
      refine ⟨_, rfl, ?_⟩
      constructor
      · intro h; cases h
      · intro h
        have he := (h hj').1
        simp only [cell] at he
        simp [he] at hne
    · rename_i hs
      have hs' : cell rows shape ⟨i.val, hi⟩ ⟨j.val, hj'⟩ =
          cell rows shape ⟨j.val, hj'⟩ ⟨i.val, hi⟩ := by simpa [cell] using hs
      split
      · rename_i he
        have he' : cell rows shape ⟨i.val, hi⟩ ⟨j.val, hj'⟩ = .equal := by
          simpa [cell, comparison] using he
        obtain ⟨r, hr, hp⟩ := equal_rows rows shape i j hi hj'
        refine ⟨r, hr, hp.trans ?_⟩
        exact ⟨fun h _ => ⟨hs', fun _ => h⟩, fun h => (h hj').2 he'⟩
      · rename_i hn
        have hn' : cell rows shape ⟨i.val, hi⟩ ⟨j.val, hj'⟩ ≠ .equal := by
          simpa [cell, comparison] using hn
        refine ⟨_, rfl, ?_⟩
        exact ⟨fun _ _ => ⟨hs', fun h => (hn' h).elim⟩, fun _ => rfl⟩

theorem check_row (rows : Rows) (shape : Shape rows) (i : Std.Usize)
    (hi : i.val < rows.val.length) :
    ∃ r, World.check_row rows i = ok r ∧ (r = .Ok () ↔ RowCoherent rows shape ⟨i.val, hi⟩) := by
  have hii : i.val < rows.val[i.val].val.length := by rw [shape ⟨_, hi⟩]; exact hi
  simp only [World.check_row, slice_index rows i hi, bind_tc_ok, vec_index _ i hii, relation_ne]
  split
  · rename_i hn
    refine ⟨_, rfl, ?_⟩
    constructor
    · intro h; cases h
    · intro h
      have he := h.1
      simp [cell, comparison] at he
      simp [he, comparison] at hn
  · rename_i he
    have he' : cell rows shape ⟨i.val, hi⟩ ⟨i.val, hi⟩ = .equal := by
      simpa [cell, comparison] using he
    obtain ⟨r, hr, hp⟩ := check_pairs rows shape i hi
    exact ⟨r, hr, by simpa [RowCoherent, he'] using hp⟩

theorem check_rows (rows : Rows) (shape : Shape rows) :
    ∃ r, World.check_rows rows = ok r ∧ (r = .Ok () ↔ ∀ i, RowCoherent rows shape i) := by
  have result := check_loop (Slice.len rows)
    (fun i => ∀ hi : i < rows.val.length, RowCoherent rows shape ⟨i, hi⟩)
    (World.check_row rows) (World.check_rows_loop.body rows) ?_ ?_
  · obtain ⟨r, hr, hp⟩ := result
    refine ⟨r, hr, hp.trans ?_⟩
    simp only [Slice.len_val]
    exact ⟨fun h c => h c.val c.isLt c.isLt, fun h j hj _ => h ⟨j, hj⟩⟩
  · intro i
    simp only [World.check_rows_loop.body]
    split
    · simp only [bind_eq_iff]
      intro r _
      cases r <;> rfl
    · rfl
  · intro i hi
    have hi' : i.val < rows.val.length := by simpa using hi
    obtain ⟨r, hr, hp⟩ := check_row rows shape i hi'
    exact ⟨r, hr, hp.trans ⟨fun h _ => h, fun h => h hi'⟩⟩

structure Validated (rows : Rows) : Prop where
  shape : Shape rows
  coherent : ∀ i, RowCoherent rows shape i

def table (rows : Rows) (valid : Validated rows) : Table (Fin rows.val.length) where
  cell := cell rows valid.shape
  diagonal i := (valid.coherent i).1
  symmetric i j := ((valid.coherent i).2 j).1
  rows h := ((valid.coherent _).2 _).2 h

theorem construct (rows : Rows) (budget : Std.Usize) :
    ∃ r, World.new rows budget = ok r ∧ match r with
      | .Ok world => world.rows = rows ∧ rows.val.length ≤ budget.val ∧ Validated rows
      | .Err _ => ¬(rows.val.length ≤ budget.val ∧ Validated rows) := by
  simp only [World.new]
  split
  · rename_i hbudget
    refine ⟨_, rfl, ?_⟩
    intro h
    have : rows.val.length > budget.val := by simpa using hbudget
    omega
  · rename_i hbudget
    have hb : rows.val.length ≤ budget.val := by simpa using hbudget
    obtain ⟨s, hs, hp⟩ := check_shape rows
    rw [hs]
    simp only [bind_tc_ok]
    cases s with
    | Err e =>
      refine ⟨_, rfl, ?_⟩
      intro h
      have := hp.mpr h.2.shape
      cases this
    | Ok u =>
      cases u
      have shape := hp.mp rfl
      obtain ⟨r, hr, hq⟩ := check_rows rows shape
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rw [hr]
      simp only [bind_tc_ok]
      cases r with
      | Err e =>
        refine ⟨_, rfl, ?_⟩
        intro h
        have := hq.mpr h.2.coherent
        cases this
      | Ok u =>
        cases u
        exact ⟨_, rfl, rfl, hb, ⟨shape, hq.mp rfl⟩⟩

theorem construct_sound (rows : Rows) (budget : Std.Usize) (world : name_world.World)
    (accepted : name_world.World.new rows budget = ok (.Ok world)) :
    world.rows = rows ∧ rows.val.length ≤ budget.val ∧ Validated rows := by
  obtain ⟨r, hr, hp⟩ := construct rows budget
  rw [accepted] at hr
  cases hr
  exact hp

theorem construct_complete (rows : Rows) (budget : Std.Usize)
    (bounded : rows.val.length ≤ budget.val) (valid : Validated rows) :
    name_world.World.new rows budget = ok (.Ok ⟨rows⟩) := by
  obtain ⟨r, hr, hp⟩ := construct rows budget
  cases r with
  | Err _ => exact (hp ⟨bounded, valid⟩).elim
  | Ok world =>
    cases world
    cases hp.1
    exact hr

end NameWorld

/-- info: 'NameWorld.relation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.relation_eq

/-- info: 'NameWorld.relation_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.relation_ne

/-- info: 'NameWorld.slice_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.slice_index

/-- info: 'NameWorld.vec_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.vec_index

/-- info: 'NameWorld.check_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.check_shape

/-- info: 'NameWorld.equal_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.equal_rows

/-- info: 'NameWorld.check_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.check_pairs

/-- info: 'NameWorld.check_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.check_row

/-- info: 'NameWorld.check_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.check_rows

/-- info: 'NameWorld.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.construct

/-- info: 'NameWorld.construct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.construct_sound

/-- info: 'NameWorld.construct_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.construct_complete

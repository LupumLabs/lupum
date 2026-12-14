import Issy.Bisimulation.Quotient

/-! A later shallower old occurrence wins. Replies coalescing in the image,
duplicate citations, an invented old reply, and slack old depth are exercised
on the actual output of the repacker. -/

namespace Issy.Bisimulation.Quotient.Examples

open MinervaOrder.Spine

private def leftSystem : LTS Unit Bool := ⟨fun _ _ _ => True⟩

private def oldRight : LTS (Fin 5) Bool := ⟨fun s a t => a = false ∧ s = 4 ∧ (t = 0 ∨ t = 1)⟩

private def newRight : LTS (Fin 3) Bool := ⟨fun s a t => a = false ∧ s = 2 ∧ t = 0⟩

private def imageRight : Fin 5 → Fin 3
  | 0 | 1 | 2 => 0
  | 3 => 1
  | 4 => 2

private def leaf (s : Fin 5) (d : Nat) : Record Unit (Fin 5) Bool :=
  ⟨(), s, .left true (), [], d⟩

private def lastRow : Record Unit (Fin 5) Bool :=
  ⟨(), 4, .left false (), [0, 1, 1, 3], 7⟩

private def graph : SpoilerGraph Unit (Fin 5) Bool :=
  ⟨[leaf 0 3, leaf 1 1, leaf 2 1, leaf 3 1, lastRow], 4⟩

private def data : Repacking Unit (Fin 5) Unit (Fin 3) Bool :=
  ⟨graph, id, imageRight, leftSystem, newRight⟩

private instance (x : Unit) (a : Bool) (y : Unit) : Decidable (data.targetLeft.step x a y) :=
  inferInstanceAs (Decidable True)
private instance (x : Fin 3) (a : Bool) (y : Fin 3) : Decidable (data.targetRight.step x a y) :=
  inferInstanceAs (Decidable (a = false ∧ x = 2 ∧ y = 0))

private theorem exactLeft : ExactImage leftSystem leftSystem id := by
  intro s a t
  exact ⟨fun hs => ⟨t, hs, rfl⟩, fun _ => trivial⟩

private theorem exactRight : ExactImage oldRight newRight imageRight := by
  intro s a t
  fin_cases s <;> fin_cases t <;> cases a <;>
    unfold newRight oldRight <;> decide

private theorem leaf_valid (i : Nat) (s : Fin 5) (d : Nat) (pos : 0 < d) :
    SpoilerGraph.ValidAt leftSystem oldRight graph.records i (leaf s d) := by
  refine ⟨pos, ?_, ?_⟩
  · simp [SpoilerGraph.Earlier, leaf]
  · constructor
    · intro a t eq
      cases eq
      exact ⟨trivial, fun _ h => by cases h.1⟩
    · intro a t eq
      cases eq

private theorem last_valid :
    SpoilerGraph.ValidAt leftSystem oldRight graph.records 4 lastRow := by
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    simp [lastRow] at hj
    rcases hj with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  · constructor
    · intro a t eq
      cases eq
      refine ⟨trivial, ?_⟩
      intro v step
      rcases step.2.2 with rfl | rfl
      · exact ⟨0, by decide, by decide, rfl, rfl⟩
      · exact ⟨1, by decide, by decide, rfl, rfl⟩
    · intro a t eq
      cases eq

private theorem old_valid : graph.Valid leftSystem oldRight := by
  refine ⟨?_, by decide⟩
  intro i hi
  change i < 5 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact leaf_valid _ _ _ (by decide)
  · exact leaf_valid _ _ _ (by decide)
  · exact leaf_valid _ _ _ (by decide)
  · exact leaf_valid _ _ _ (by decide)
  · exact last_valid

/-- All five old rows satisfy the abstract input contract. -/
theorem weak_input_repacked : Exact leftSystem newRight (data.pack (by decide)) :=
  data.pack_exact (T := leftSystem) (U := oldRight) old_valid exactLeft exactRight

/-- The duplicate old citation strictly separates the input and output contracts. -/
theorem weak_input_has_duplicate : ¬ Exact leftSystem oldRight graph := by
  intro ex
  exact (by decide : ¬ ([0,1,1,3] : List Nat).Nodup) (ex.replies 4 (by decide))

private instance (n : Nat) : OfNat data.Index n := inferInstanceAs (OfNat (Fin 5) n)

private theorem actual_order : data.order = [1, 3, 4] := by
  rw [data.order_spec]
  simp only [data.representative_spec]
  change ([1,3,4] : List data.Index).mergeSort _ = _
  apply List.mergeSort_of_pairwise
  decide +kernel

private theorem first_children : data.children 1 = [] := by decide +kernel
private theorem other_children : data.children 3 = [] := by decide +kernel
private theorem root_children : data.children 4 = [1] := by
  rw [data.children_spec]
  simp only [data.representative_spec]
  decide +kernel

private theorem first_height : data.height 1 = 1 := by rw [Repacking.height_eq, first_children]; rfl
private theorem other_height : data.height 3 = 1 := by rw [Repacking.height_eq, other_children]; rfl
private theorem root_height : data.height 4 = 2 := by rw [Repacking.height_eq, root_children]; simp [first_height]

/-- Old keys at indices zero through two coalesce. Index one wins the depth tie;
index zero is earlier but its old certified depth is three. -/
theorem later_minimizer :
    (data.representative ⟨0, by decide⟩).val = 1 ∧
      (data.order.map Fin.val) = [1,3,4] := by
  rw [actual_order, data.representative_spec]
  decide +kernel

/-- The actual emitted root retains one reply to key zero, drops the invented
reply to key one, and recomputes depth two from a depth-one child. -/
theorem expected_rows :
    let g := data.pack (by decide)
    g.root = 2 ∧ (g.records.map fun r => (r.right.val,r.replies,r.depth)) =
      [(0, [], 1), (1, [], 1), (2, [0], 2)] := by
  change data.position (data.representative 4) = 2 ∧
    ((data.order.map data.row).map _) = _
  have rootRep : data.representative 4 = 4 := by rw [data.representative_spec]; decide +kernel
  have fields (i : data.Index) :
      ((data.row i).right.val, (data.row i).replies, (data.row i).depth) =
        ((data.key i).2.val, (data.children i).map data.position, data.height i) := by rw [data.row_fields]
  simp only [rootRep, actual_order, List.map_cons, List.map_nil, fields, first_children,
    other_children, root_children, first_height, other_height, root_height, data.position_eq]
  decide +kernel

private def coalescingRun : Bool :=
  let g := data.pack old_valid.2
  let fields (r : Record Unit (Fin 3) Bool) :=
    (r.right.val, (match r.challenge with | .left a _ => some a | .right _ _ => none), r.replies, r.depth)
  g.root == 2 && g.records.map fields == [(0, some true, [], 1), (1, some true, [], 1), (2, some false, [0], 2)]

#guard coalescingRun

private def mirrorOld : LTS (Fin 3) Bool :=
  ⟨fun s a t => a = false ∧ t = if s = 0 then 1 else s⟩

private def mirrorNew : LTS (Fin 2) Bool := ⟨fun s a t => a = false ∧ t = s⟩

private def mirrorMap (s : Fin 3) : Fin 2 := if s = 2 then 1 else 0

private def rightLeaf (s : Fin 3) : Record (Fin 3) Unit Bool := ⟨s, (), .right true (), [], 1⟩

private def rightRoot : Record (Fin 3) Unit Bool := ⟨0, (), .right false (), [0], 2⟩

private def mirrorGraph : SpoilerGraph (Fin 3) Unit Bool := ⟨[rightLeaf 1, rightRoot, rightLeaf 2], 1⟩

private def mirror : Repacking (Fin 3) Unit (Fin 2) Unit Bool :=
  ⟨mirrorGraph, mirrorMap, id, mirrorNew, leftSystem⟩

private instance (x : Fin 2) (a : Bool) (y : Fin 2) : Decidable (mirror.targetLeft.step x a y) :=
  inferInstanceAs (Decidable (a = false ∧ y = x))
private instance (x : Unit) (a : Bool) (y : Unit) : Decidable (mirror.targetRight.step x a y) :=
  inferInstanceAs (Decidable True)
private instance (n : Nat) : OfNat mirror.Index n := inferInstanceAs (OfNat (Fin 3) n)

private theorem mirror_image : ExactImage mirrorOld mirrorNew mirrorMap := by
  intro s a t
  fin_cases s <;> fin_cases t <;> cases a <;> unfold mirrorNew mirrorOld <;> decide

private theorem rightLeaf_valid (s : Fin 3) (i : Nat) :
    SpoilerGraph.ValidAt mirrorOld leftSystem mirrorGraph.records i (rightLeaf s) := by
  refine ⟨Nat.zero_lt_one, ?_, ?_⟩
  · simp [SpoilerGraph.Earlier, rightLeaf]
  · constructor
    · intro a t eq; cases eq
    · intro a t eq
      cases eq
      exact ⟨trivial, fun _ h => by cases h.1⟩

private theorem mirror_valid : mirrorGraph.Valid mirrorOld leftSystem := by
  refine ⟨?_, by decide⟩
  intro i hi
  change i < 3 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact rightLeaf_valid 1 0
  · refine ⟨by exact (by decide : 0 < 2), ?_, ?_⟩
    · intro j hj
      change j ∈ ([0] : List Nat) at hj
      obtain rfl := List.mem_singleton.1 hj
      exact ⟨by decide, by decide, by exact (by decide : 1 < 2)⟩
    · constructor
      · intro a t eq; cases eq
      · intro a t eq
        cases eq
        refine ⟨trivial, ?_⟩
        intro s step
        obtain ⟨_, rfl⟩ := step
        exact ⟨0, by exact (by decide : 0 ∈ ([0] : List Nat)), by decide, rfl, rfl⟩
  · exact rightLeaf_valid 2 2

/-- The actual non-last root uses a right challenge with label false. A different old row
supplies the right challenge with label true at its redirected depth-one root. -/
theorem right_root_redirected :
    let g := mirror.pack (by decide)
    let r := g.records[g.root]'(mirror.pack_root_lt _)
    mirror.source.root + 1 < mirror.source.records.length ∧
      (mirror.source.records[mirror.source.root]'(by decide)).challenge = .right false () ∧
      (mirror.source.records[mirror.source.root]'(by decide)).depth = 2 ∧
      Exact mirrorNew leftSystem g ∧ g.root = 0 ∧ r.challenge = .right true () ∧ r.depth = 1 := by
  dsimp only
  have rep : mirror.representative 1 = 0 := by rw [mirror.representative_spec]; decide +kernel
  have order : mirror.order = [0,2] := by
    rw [mirror.order_spec]
    simp only [mirror.representative_spec]
    change ([0,2] : List mirror.Index).mergeSort _ = _
    apply List.mergeSort_of_pairwise
    decide +kernel
  refine ⟨by decide, rfl, rfl,
    mirror.pack_exact (T := mirrorOld) (U := leftSystem) mirror_valid mirror_image exactLeft, ?_, ?_, ?_⟩
  · change mirror.position (mirror.representative 1) = 0
    rw [mirror.position_eq, rep, order]; decide +kernel
  · rw [mirror.root_record, mirror.row_fields]
    change mirror.challenge (mirror.representative 1) = _
    rw [rep]; rfl
  · rw [mirror.root_record]
    change mirror.height (mirror.representative 1) = 1
    have empty : mirror.children 0 = [] := by rw [mirror.children_spec]; rfl
    rw [rep, Repacking.height_eq, empty]
    rfl

/-- Packing redirects the root, while querying its discarded row still recovers its replies and depth. -/
private def redirectedRootRun : Bool :=
  let g := mirror.pack mirror_valid.2
  let fields (r : Record (Fin 2) Unit Bool) :=
    (r.left.val, (match r.challenge with | .right a _ => some a | .left _ _ => none), r.replies, r.depth)
  g.root == 0 && g.records.map fields == [(0, some true, [], 1), (1, some true, [], 1)] &&
    fields (mirror.row 1) == (0, some false, [0], 2)

#guard redirectedRootRun

/-! Two leaves and two rows in each of the next thirty layers share both
predecessors. A single root cites both rows at depth 31. -/

private def layerReplies (i : Nat) : List Nat :=
  if i < 2 then [] else [i / 2 * 2 - 2, i / 2 * 2 - 1]

private def layerLeft : LTS Unit Unit := ⟨fun _ _ _ => True⟩
private def layerRight : LTS (Fin 63) Unit := ⟨fun s _ t => t.val ∈ layerReplies s.val⟩

private def layerRow (s : Fin 63) : Record Unit (Fin 63) Unit :=
  ⟨(), s, .left () (), layerReplies s.val, s.val / 2 + 1⟩

private def layers : SpoilerGraph Unit (Fin 63) Unit := ⟨List.ofFn layerRow, 62⟩

private def shared : Repacking Unit (Fin 63) Unit (Fin 63) Unit :=
  ⟨layers, id, id, layerLeft, layerRight⟩

private instance (s a t : Unit) : Decidable (shared.targetLeft.step s a t) :=
  inferInstanceAs (Decidable True)
private instance (s : Fin 63) (a : Unit) (t : Fin 63) : Decidable (shared.targetRight.step s a t) :=
  inferInstanceAs (Decidable (t.val ∈ layerReplies s.val))

private theorem layers_length : layers.records.length = 63 := List.length_ofFn

private theorem layers_at (i : Nat) (hi : i < layers.records.length) :
    layers.records[i] = layerRow ⟨i, layers_length ▸ hi⟩ := List.getElem_ofFn hi

private theorem layer_child {i j : Nat} (mem : j ∈ layerReplies i) :
    j < i ∧ j / 2 + 1 < i / 2 + 1 := by
  by_cases small : i < 2
  · simp [layerReplies, small] at mem
  · simp [layerReplies, small] at mem
    rcases mem with rfl | rfl <;> omega

private theorem layers_valid : layers.Valid layerLeft layerRight := by
  refine ⟨?_, by rw [layers_length]; decide⟩
  intro i hi
  rw [layers_at]
  refine ⟨Nat.zero_lt_succ _, ?_, ?_⟩
  · intro j cited
    have child := layer_child (i := i) cited
    exact ⟨lt_trans child.1 hi, child.1, by rw [layers_at]; exact child.2⟩
  · constructor
    · intro a t eq
      cases eq
      refine ⟨trivial, ?_⟩
      intro v step
      have bound : v.val < layers.records.length := by rw [layers_length]; exact v.isLt
      exact ⟨v.val, step, bound, by rw [layers_at], by rw [layers_at]; rfl⟩
    · intro a t eq; cases eq

private theorem layers_exact : Exact layerLeft layerRight layers where
  valid := layers_valid
  keys := by
    change ((List.ofFn layerRow).map _).Nodup
    rw [List.ofFn_eq_map, List.map_map]
    apply List.Nodup.map_on _ (List.nodup_finRange _)
    intro i hi j hj h
    exact congrArg Prod.snd h
  replies := by
    intro i hi
    rw [layers_at]
    change (layerReplies i).Nodup
    by_cases small : i < 2
    · simp [layerReplies, small]
    · simp [layerReplies, small]; omega
  legal := by
    intro i hi j cited
    rw [layers_at] at cited ⊢
    have child := layer_child (i := i) cited
    refine ⟨lt_trans child.1 hi, ?_⟩
    rw [layers_at j]
    exact ⟨rfl, cited⟩
  depth := by
    intro i hi
    rw [layers_at]
    change i / 2 + 1 =
      1 + ((layerReplies i).map fun j => ((layers.records[j]?).map Record.depth).getD 0).foldl max 0
    by_cases small : i < 2
    · simp [layerReplies, small]
    · have first : i / 2 * 2 - 2 < layers.records.length := by omega
      have second : i / 2 * 2 - 1 < layers.records.length := by omega
      have read (j : Nat) (hj : j < layers.records.length) :
          ((layers.records[j]?).map Record.depth).getD 0 = j / 2 + 1 := by
        rw [List.getElem?_eq_getElem hj, layers_at]; rfl
      simp only [layerReplies, if_neg small, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil, Nat.zero_max, read _ first, read _ second]
      omega

private theorem identity_image {S A : Type*} (T : LTS S A) : ExactImage T T id :=
  fun _ _ t => ⟨fun step => ⟨t, step, rfl⟩, fun ⟨_, step, eq⟩ => eq ▸ step⟩

/-- The 63-row identity instance certifies both the original and the repacked graph. -/
theorem high_sharing_repacked :
    Exact layerLeft layerRight layers ∧ Exact layerLeft layerRight (shared.pack layers_valid.2) :=
  ⟨layers_exact, shared.pack_exact layers_valid (identity_image _) (identity_image _)⟩

/-- Evaluate every output row on the graph with 122 citations and root depth 32. -/
private def highSharingRun : Bool :=
  let g := shared.pack layers_valid.2
  let contents (r : Record Unit (Fin 63) Unit) :=
    (r.right.val, (match r.challenge with | .left _ _ => true | .right _ _ => false), r.replies, r.depth)
  g.records.length == 63 && (g.records.map (fun r => r.replies.length)).sum == 122 &&
    g.root == 62 && (g.records[g.root]?).map Record.depth == some 32 &&
    g.records.map contents == layers.records.map contents

#guard highSharingRun

private def leafLeft (X : Type*) : LTS X Unit := ⟨fun s _ t => s = t⟩
private def leafRight (Y : Type*) : LTS Y Unit := ⟨fun _ _ _ => False⟩

private def leafRow {X Y : Type*} {n : Nat} (pairs : Fin n → X × Y) (i : Fin n) : Record X Y Unit :=
  let (x, y) := pairs i
  ⟨x, y, .left () x, [], 1⟩

private def leafGraph {X Y : Type*} {n : Nat} (pairs : Fin n → X × Y) (root : Fin n) :
    SpoilerGraph X Y Unit := ⟨List.ofFn (leafRow pairs), root.val⟩

private theorem leafGraph_exact {X Y : Type*} {n : Nat} (pairs : Fin n → X × Y)
    (inj : Function.Injective pairs) (root : Fin n) : Exact (leafLeft X) (leafRight Y) (leafGraph pairs root) := by
  let g := leafGraph pairs root
  have size : g.records.length = n := List.length_ofFn (f := leafRow pairs)
  have atRow (i : Nat) (hi : i < g.records.length) : g.records[i] = leafRow pairs ⟨i, size ▸ hi⟩ :=
    List.getElem_ofFn (f := leafRow pairs) hi
  change Exact (leafLeft X) (leafRight Y) g
  constructor
  · refine ⟨?_, by rw [size]; exact root.isLt⟩
    intro i hi
    rw [atRow i hi]
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · intro j mem; cases mem
    · constructor
      · intro a t eq
        cases eq
        exact ⟨rfl, fun _ step => False.elim step⟩
      · intro a t eq; cases eq
  · change ((List.ofFn (leafRow pairs)).map fun r => (r.left, r.right)).Nodup
    rw [List.ofFn_eq_map, List.map_map]
    apply List.Nodup.map_on _ (List.nodup_finRange _)
    intro i _ j _ eq
    exact inj eq
  · intro i hi; rw [atRow i hi]; exact List.nodup_nil
  · intro i hi j mem; rw [atRow i hi] at mem; cases mem
  · intro i hi; rw [atRow i hi]; rfl

private def leafFields {X Y : Type*} (r : Record X Y Unit) :=
  (r.left, r.right, (match r.challenge with | .left _ s => some s | .right _ _ => none), r.replies, r.depth)

/-! The full 64-by-64 identity certificate contains every pair as a depth-one leaf. -/

private def gridPair (i : Fin 4096) : Fin 64 × Fin 64 :=
  (⟨i.val / 64, by have := i.isLt; omega⟩, ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩)

private theorem gridPair_injective : Function.Injective gridPair := by
  intro i j eq
  have left := congrArg (fun p : Fin 64 × Fin 64 => p.1.val) eq
  have right := congrArg (fun p : Fin 64 × Fin 64 => p.2.val) eq
  change i.val / 64 = j.val / 64 at left
  change i.val % 64 = j.val % 64 at right
  apply Fin.ext
  omega

private def grid := leafGraph gridPair ⟨4095, by decide⟩
private abbrev gridLeft := leafLeft (Fin 64)
private abbrev gridRight := leafRight (Fin 64)

private def fullWidth : Repacking (Fin 64) (Fin 64) (Fin 64) (Fin 64) Unit :=
  ⟨grid, id, id, gridLeft, gridRight⟩

private instance (s : Fin 64) (a : Unit) (t : Fin 64) : Decidable (fullWidth.targetLeft.step s a t) :=
  inferInstanceAs (Decidable (s = t))
private instance (s : Fin 64) (a : Unit) (t : Fin 64) : Decidable (fullWidth.targetRight.step s a t) :=
  inferInstanceAs (Decidable False)

private theorem grid_exact : Exact gridLeft gridRight grid :=
  leafGraph_exact gridPair gridPair_injective ⟨4095, by decide⟩

/-- Every one of the 4,096 distinct pairs is accepted before and after identity transport. -/
theorem full_width_repacked :
    Exact gridLeft gridRight grid ∧ Exact gridLeft gridRight (fullWidth.pack grid_exact.valid.2) :=
  ⟨grid_exact, fullWidth.pack_exact grid_exact.valid (identity_image _) (identity_image _)⟩

private def fullWidthRun : Bool :=
  let g := fullWidth.pack grid_exact.valid.2
  g.records.length == 4096 && g.root == 4095 &&
    (g.records.map fun r => r.replies.length).sum == 0 && (g.records[g.root]?).map Record.depth == some 1 &&
    g.records.map leafFields == grid.records.map leafFields

#guard fullWidthRun

/-! Here every row has a different left coordinate. The coded path uses the Nat
coordinates directly, avoiding a quadratic equality-only name lookup. -/

private def distinctPair (i : Fin 4096) : Nat × Nat := (i.val, 0)
private def distinct := leafGraph distinctPair ⟨4095, by decide⟩

private def fullCoordinate : Repacking Nat Nat Nat Nat Unit :=
  ⟨distinct, id, id, leafLeft Nat, leafRight Nat⟩

private instance (s : Nat) (a : Unit) (t : Nat) : Decidable (fullCoordinate.targetLeft.step s a t) :=
  inferInstanceAs (Decidable (s = t))
private instance (s : Nat) (a : Unit) (t : Nat) : Decidable (fullCoordinate.targetRight.step s a t) :=
  inferInstanceAs (Decidable False)

private theorem distinct_exact : Exact (leafLeft Nat) (leafRight Nat) distinct :=
  leafGraph_exact distinctPair (fun _ _ eq => Fin.ext (congrArg Prod.fst eq)) ⟨4095, by decide⟩

private def fullCoordinateRun : Bool :=
  let code := Function.Embedding.refl Nat
  let g := fullCoordinate.packCoded code code distinct_exact.valid.2
  g.records.length == 4096 && g.root == 4095 && g.records.map leafFields == distinct.records.map leafFields

#guard fullCoordinateRun

/-! A depth-two root has one distinct reply per leaf and cites the first leaf
again at the end. The packed order must keep that last occurrence. -/

private def fanRow (width : Nat) (i : Fin (width + 1)) : Record Nat Nat Unit :=
  if i.val < width then ⟨0, i.val, .left () 0, [], 1⟩
  else ⟨0, i.val, .left () 0, List.range width ++ [0], 2⟩

private def fanGraph (width : Nat) : SpoilerGraph Nat Nat Unit :=
  ⟨List.ofFn (fanRow width), width⟩

private def fanRight (width : Nat) : LTS Nat Unit := ⟨fun s _ t => s = width ∧ t < width⟩

private def fan (width : Nat) : Repacking Nat Nat Nat Nat Unit :=
  ⟨fanGraph width, id, id, leafLeft Nat, fanRight width⟩

private instance (width s : Nat) (a : Unit) (t : Nat) : Decidable ((fan width).targetLeft.step s a t) :=
  inferInstanceAs (Decidable (s = t))
private instance (width s : Nat) (a : Unit) (t : Nat) : Decidable ((fan width).targetRight.step s a t) :=
  inferInstanceAs (Decidable (s = width ∧ t < width))

private theorem fan_valid (width : Nat) (positive : 0 < width) :
    (fanGraph width).Valid (leafLeft Nat) (fanRight width) := by
  have size : (fanGraph width).records.length = width + 1 := List.length_ofFn
  have atRow (i : Nat) (hi : i < (fanGraph width).records.length) :
      (fanGraph width).records[i] = fanRow width ⟨i, size ▸ hi⟩ := List.getElem_ofFn hi
  refine ⟨?_, by simpa only [fanGraph, List.length_ofFn] using Nat.lt_succ_self width⟩
  intro i hi
  rw [atRow]
  by_cases leaf : i < width
  · rw [fanRow, if_pos leaf]
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · intro j mem
      cases mem
    · constructor
      · intro a t move
        cases move
        exact ⟨rfl, fun _ step => (Nat.ne_of_lt leaf step.1).elim⟩
      · intro a t move
        cases move
  · have top : i = width := by rw [size] at hi; omega
    subst i
    rw [fanRow, if_neg (Nat.lt_irrefl width)]
    refine ⟨Nat.zero_lt_succ 1, ?_, ?_⟩
    · intro j mem
      change j ∈ List.range width ++ [0] at mem
      have prior : j < width := by
        rw [List.mem_append, List.mem_range, List.mem_singleton] at mem
        rcases mem with h | rfl
        · exact h
        · exact positive
      have bound : j < (fanGraph width).records.length := prior.trans hi
      refine ⟨bound, prior, ?_⟩
      rw [atRow j bound, fanRow, if_pos prior]
      exact Nat.lt_succ_self 1
    · constructor
      · intro a t move
        cases move
        refine ⟨rfl, ?_⟩
        intro v step
        have bound : v < (fanGraph width).records.length := step.2.trans hi
        refine ⟨v, List.mem_append_left _ (List.mem_range.2 step.2), bound, ?_, ?_⟩
        · rw [atRow v bound, fanRow, if_pos step.2]
        · rw [atRow v bound, fanRow, if_pos step.2]
      · intro a t move
        cases move

private def wideFanRun : Bool :=
  let width := 65536
  let code := Function.Embedding.refl Nat
  let g := (fan width).packCoded code code (fan_valid width (by decide)).2
  g.records.length == width + 1 && g.root == width &&
    (g.records[g.root]?).map (fun r => (r.replies, r.depth)) ==
      some ((List.range width).drop 1 ++ [0], 2)

#guard wideFanRun

end Issy.Bisimulation.Quotient.Examples

/-- info: 'Issy.Bisimulation.Quotient.Examples.weak_input_repacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.weak_input_repacked

/-- info: 'Issy.Bisimulation.Quotient.Examples.weak_input_has_duplicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.weak_input_has_duplicate

/-- info: 'Issy.Bisimulation.Quotient.Examples.later_minimizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.later_minimizer

/-- info: 'Issy.Bisimulation.Quotient.Examples.expected_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.expected_rows

/-- info: 'Issy.Bisimulation.Quotient.Examples.right_root_redirected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.right_root_redirected

/-- info: 'Issy.Bisimulation.Quotient.Examples.high_sharing_repacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.high_sharing_repacked

/-- info: 'Issy.Bisimulation.Quotient.Examples.full_width_repacked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Examples.full_width_repacked

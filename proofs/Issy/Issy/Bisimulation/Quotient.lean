import Issy.Bisimulation.Certificate
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.MinMax

/-! A finite spoiler graph transports along two maps whose labelled successor images
are exact. The construction reads only the old challenge graph, its labels and
the target step predicates on candidate cited pairs. It chooses one least-depth
old occurrence per mapped pair and recomputes depths after redirecting replies. -/

namespace Issy.Bisimulation.Quotient

open MinervaOrder.Spine

variable {L R X Y A : Type*}

def ExactImage (S : LTS L A) (T : LTS X A) (f : L → X) : Prop :=
  ∀ s a t, T.step (f s) a t ↔ ∃ s', S.step s a s' ∧ f s' = t

/-- The child key names the challenged target and one actual defender successor. -/
def Responds (T : LTS X A) (U : LTS Y A) (x : X) (y : Y) :
    Challenge X Y A → X → Y → Prop
  | .left a t, u, v => u = t ∧ U.step y a v
  | .right a t, u, v => v = t ∧ T.step x a u

instance instDecidableResponds [DecidableEq X] [DecidableEq Y]
    (T : LTS X A) (U : LTS Y A) [∀ x a t, Decidable (T.step x a t)]
    [∀ y a t, Decidable (U.step y a t)] (x : X) (y : Y)
    (c : Challenge X Y A) (u : X) (v : Y) : Decidable (Responds T U x y c u v) := by
  cases c <;> unfold Responds <;> infer_instance

/-- In addition to validity, every citation is genuine, unique, and contributes
to the exact serialized depth. Together with distinct pair keys this gives one
citation for each defender reply. -/
structure Exact (T : LTS X A) (U : LTS Y A) (G : SpoilerGraph X Y A) : Prop where
  valid : G.Valid T U
  keys : (G.records.map fun r => (r.left, r.right)).Nodup
  replies : ∀ i (hi : i < G.records.length), G.records[i].replies.Nodup
  legal : ∀ i (hi : i < G.records.length) j, j ∈ G.records[i].replies →
    ∃ hj : j < G.records.length, Responds T U G.records[i].left G.records[i].right
      G.records[i].challenge G.records[j].left G.records[j].right
  depth : ∀ i (hi : i < G.records.length), G.records[i].depth =
    1 + (G.records[i].replies.map (fun j => ((G.records[j]?).map Record.depth).getD 0)).foldl max 0

/-- The cited pairs are exactly the actual defender replies to this row’s chosen challenge. -/
theorem Exact.cites_iff {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (h : Exact T U G) (i : Nat) (hi : i < G.records.length) (x : X) (y : Y) :
    SpoilerGraph.Cites G.records G.records[i] x y ↔
      Responds T U G.records[i].left G.records[i].right G.records[i].challenge x y := by
  constructor
  · rintro ⟨j, cited, bound, rfl, rfl⟩
    exact (h.legal i hi j cited).choose_spec
  · have cover := (h.valid.1 i hi).2.2
    cases hc : G.records[i].challenge with
    | left a t =>
      rintro ⟨rfl, step⟩
      exact (cover.1 a _ hc).2 y step
    | right a t =>
      rintro ⟨rfl, step⟩
      exact (cover.2 a _ hc).2 x step

structure Repacking (L R X Y A : Type*) where
  source : SpoilerGraph L R A
  left : L → X
  right : R → Y
  targetLeft : LTS X A
  targetRight : LTS Y A

namespace Repacking

variable (D : Repacking L R X Y A)

abbrev Index := Fin D.source.records.length

def old (i : D.Index) : Record L R A := D.source.records[i.val]

def key (i : D.Index) : X × Y := (D.left (D.old i).left, D.right (D.old i).right)

def rank (i : D.Index) : Nat := (D.old i).depth

def challenge (i : D.Index) : Challenge X Y A :=
  match (D.old i).challenge with
  | .left a s => .left a (D.left s)
  | .right a s => .right a (D.right s)

variable [DecidableEq X] [DecidableEq Y]

private def group (i : D.Index) : List D.Index :=
  (List.finRange _).filter (fun j => decide (D.key j = D.key i))

private theorem mem_group (i j : D.Index) : j ∈ D.group i ↔ D.key j = D.key i := by
  simp [group, List.mem_finRange]

private structure Entry (X Y A : Type*) where
  key : X × Y
  rank : Nat
  challenge : Challenge X Y A
  replies : List Nat

private def project (r : Record L R A) : Entry X Y A :=
  ⟨(D.left r.left, D.right r.right), r.depth, (match r.challenge with
    | .left a s => .left a (D.left s) | .right a s => .right a (D.right s)), r.replies⟩

/-- Storing the array itself keeps construction outside lookup lambdas after compilation. -/
private structure Column (n : Nat) (β : Type*) where
  values : Vector β n

private instance {n : Nat} {β : Type*} : CoeFun (Column n β) (fun _ => Fin n → β) :=
  ⟨fun column i => column.values[i.val]⟩

/-- One traversal materializes the projected source in an array. -/
private def projected : Column D.source.records.length (Entry X Y A) :=
  ⟨⟨D.source.records.toArray.map D.project, by simp⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem projected_eq (i : D.Index) :
    D.projected i = ⟨D.key i, D.rank i, D.challenge i, (D.old i).replies⟩ := by
  change (D.source.records.toArray.map D.project)[i.val]'(by simp [i.isLt]) = _
  simp only [Array.getElem_map, List.getElem_toArray]
  rfl

private def memo {n : Nat} {β : Type*} (f : Fin n → β) : Column n β := ⟨Vector.ofFn f⟩

private def coordinateNames {ι : Type*} (indices : List ι) (key : ι → X × Y) : List X × List Y :=
  ((indices.map (fun i => (key i).1)).eraseDups, (indices.map (fun i => (key i).2)).eraseDups)

private def codeOf (names : List X × List Y) (key : X × Y) : Nat × Nat :=
  (names.1.idxOf key.1, names.2.idxOf key.2)

private theorem codes_eq_iff {ι : Type*} (indices : List ι) (key : ι → X × Y) {i j : ι}
    (hi : i ∈ indices) :
    codeOf (coordinateNames indices key) (key i) = codeOf (coordinateNames indices key) (key j) ↔
      key i = key j := by
  constructor
  · intro eq
    exact Prod.ext ((List.idxOf_inj (List.mem_eraseDups.2 (List.mem_map_of_mem hi
      (f := fun k => (key k).1)))).1 (congrArg Prod.fst eq))
      ((List.idxOf_inj (List.mem_eraseDups.2 (List.mem_map_of_mem hi
      (f := fun k => (key k).2)))).1 (congrArg Prod.snd eq))
  · intro eq
    rw [eq]

private def chooseIndex {ι : Type*} (rank : ι → Nat) (old : Option ι) (i : ι) : ι :=
  match old with
  | none => i
  | some j => if rank i < rank j then i else j

private def insertWinner {ι : Type*} (code : ι → Nat × Nat) (rank : ι → Nat)
    (best : Std.HashMap (Nat × Nat) ι) (i : ι) : Std.HashMap (Nat × Nat) ι :=
  let k := code i
  best.insert k (chooseIndex rank best[k]? i)

/-- Scanning in old-index order and replacing only on a strict improvement
implements the original first minimizer independently in every bucket. -/
private theorem winners_eq {ι : Type*} (code : ι → Nat × Nat) (rank : ι → Nat) (xs : List ι)
    (k : Nat × Nat) :
    (xs.foldl (insertWinner code rank) ∅)[k]? =
      ((xs.filter fun i => decide (code i = k)).argmin rank) := by
  induction xs using List.reverseRecOn with
  | nil => exact Std.HashMap.getElem?_empty
  | append_singleton xs i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, insertWinner,
      Std.HashMap.getElem?_insert, List.filter_append]
    by_cases same : code i = k
    · simp only [same, beq_self_eq_true, if_true, decide_true, List.filter_cons_of_pos,
        List.filter_nil, List.argmin_concat, ih]
      cases ((xs.filter fun b => decide (code b = k)).argmin rank) with
      | none => rfl
      | some j => simp only [chooseIndex]; split <;> rfl
    · simp [same, ih]

private def representativesUsing (indices : List D.Index) (entry : D.Index → Entry X Y A)
    (code : D.Index → Nat × Nat) :
    Column D.source.records.length D.Index :=
  let code := memo code
  let winners := indices.foldl (insertWinner code fun i => (entry i).rank) ∅
  memo fun i => winners[code i]?.getD i

private def representatives (indices : List D.Index) (entry : D.Index → Entry X Y A) :
    Column D.source.records.length D.Index :=
  let names := coordinateNames indices fun i => (entry i).key
  D.representativesUsing indices entry (fun i => codeOf names (entry i).key)

private def codedRepresentatives (indices : List D.Index) (entry : D.Index → Entry X Y A)
    (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat) : Column D.source.records.length D.Index :=
  D.representativesUsing indices entry
    (fun i => let key := (entry i).key; (leftCode key.1, rightCode key.2))

/-- The first old occurrence of minimum depth at each image pair. This equality-only
fallback can take quadratically many coordinate comparisons in the source row count. -/
def representative : D.Index → D.Index :=
  ⇑(D.representatives (List.finRange _) D.projected)

/-- Use supplied injective codes for the projected coordinates, avoiding list-based
coordinate discovery and lookup. The first occurrence still wins a depth tie. -/
def representativeCoded (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat) : D.Index → D.Index :=
  ⇑(D.codedRepresentatives (List.finRange _) D.projected leftCode rightCode)

private theorem representativesUsing_eq (code : D.Index → Nat × Nat)
    (sameKey : ∀ j k, code j = code k ↔ D.key j = D.key k) (i : D.Index) :
    D.representativesUsing (List.finRange _) D.projected code i =
      ((D.group i).argmin D.rank).getD i := by
  simp only [representativesUsing, winners_eq, D.projected_eq, group, memo, Vector.getElem_ofFn]
  congr 2
  apply List.filter_congr
  intro j _
  simp only [decide_eq_decide]
  exact sameKey j i

private theorem representative_eq (i : D.Index) :
    D.representative i = ((D.group i).argmin D.rank).getD i := by
  unfold representative representatives
  apply D.representativesUsing_eq
  intro j k
  simpa only [D.projected_eq] using
    codes_eq_iff (List.finRange _) D.key (i := j) (j := k) (List.mem_finRange j)

/-- Supplied codes produce the same representative indices as the equality-only fallback. -/
theorem representativeCoded_eq (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat) (i : D.Index) :
    D.representativeCoded leftCode rightCode i = D.representative i := by
  rw [D.representative_eq]
  unfold representativeCoded codedRepresentatives
  apply D.representativesUsing_eq
  intro j k
  simp only [D.projected_eq]
  exact ⟨fun eq => Prod.ext (leftCode.injective (congrArg Prod.fst eq))
    (rightCode.injective (congrArg Prod.snd eq)), fun eq => by rw [eq]⟩

/-- The computed representative is the first depth minimizer in the original source order. -/
theorem representative_spec (i : D.Index) : D.representative i =
    (((List.finRange _).filter fun j => decide (D.key j = D.key i)).argmin D.rank).getD i :=
  D.representative_eq i

private theorem argmin_eq (i : D.Index) :
    (D.group i).argmin D.rank = some (D.representative i) := by
  have member := (D.mem_group i i).2 rfl
  cases eq : (D.group i).argmin D.rank with
  | none => simp [List.argmin_eq_none.mp eq] at member
  | some j => simp [D.representative_eq, eq]

theorem representative_key (i : D.Index) : D.key (D.representative i) = D.key i :=
  (D.mem_group i _).mp (List.argmin_mem (D.argmin_eq i))

theorem representative_rank_le {i j : D.Index} (same : D.key i = D.key j) :
    D.rank (D.representative j) ≤ D.rank i :=
  List.le_of_mem_argmin ((D.mem_group j i).2 same) (D.argmin_eq j)

/-- Among all minimizers at this key, the first old index supplies its challenge. -/
theorem representative_earliest {i j : D.Index} (same : D.key i = D.key j)
    (tie : D.rank i = D.rank (D.representative j)) : D.representative j ≤ i := by
  have hi := (D.mem_group j i).2 same
  have hr := List.argmin_mem (D.argmin_eq j)
  have places := List.index_of_argmin (D.argmin_eq j) hi tie.le
  rcases eq_or_lt_of_le places with eq | lt
  · exact ((List.idxOf_inj hr).1 eq).le
  · have sorted : (List.finRange D.source.records.length).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.2 fun a b ha hb h => by
        simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using h
    have sortedGroup : (D.group j).Pairwise (· < ·) := sorted.filter _
    have h := (List.pairwise_iff_getElem.1 sortedGroup) _ _
      (List.idxOf_lt_length_of_mem hr) (List.idxOf_lt_length_of_mem hi) lt
    simpa only [List.getElem_idxOf] using h.le

theorem representative_congr {i j : D.Index} (same : D.key i = D.key j) :
    D.representative i = D.representative j := by
  have groupEq : D.group i = D.group j := by simp [group, same]
  exact Option.some.inj ((D.argmin_eq i).symm.trans (groupEq ▸ D.argmin_eq j))

private theorem representative_fixed (i : D.Index) :
    D.representative (D.representative i) = D.representative i :=
  D.representative_congr (D.representative_key i)

private def chosen := (List.finRange D.source.records.length).filter
  (fun i => decide (D.representative i = i))

private def orderFor (indices : List D.Index) (entry : D.Index → Entry X Y A)
    (rep : D.Index → D.Index) : List D.Index :=
  (indices.filter fun i => decide (rep i = i)).mergeSort
    fun i j => decide ((entry i).rank ≤ (entry j).rank)

/-- One old challenge per image pair, sorted by the chosen old depth. -/
def order : List D.Index :=
  let indices := List.finRange D.source.records.length
  let entry := D.projected
  D.orderFor indices entry (D.representatives indices entry)

private theorem order_eq : D.order = D.chosen.mergeSort (fun i j => decide (D.rank i ≤ D.rank j)) := by
  change ((List.finRange _).filter (fun i => decide (D.representative i = i))).mergeSort _ = _
  simp only [D.projected_eq, chosen]

/-- The packed order is the stable depth sort of the fixed representative indices. -/
theorem order_spec : D.order = ((List.finRange _).filter fun i => decide (D.representative i = i)).mergeSort
    (fun i j => decide (D.rank i ≤ D.rank j)) := D.order_eq

private theorem order_perm : D.order.Perm D.chosen := D.order_eq ▸ List.mergeSort_perm _ _

private theorem mem_order (i : D.Index) : i ∈ D.order ↔ D.representative i = i :=
  D.order_perm.mem_iff.trans (by simp [chosen, List.mem_finRange])

private theorem order_nodup : D.order.Nodup :=
  D.order_perm.symm.nodup ((List.nodup_finRange _).filter _)

private theorem order_sorted : D.order.Pairwise (fun i j => D.rank i ≤ D.rank j) := by
  rw [D.order_eq]
  apply (List.pairwise_mergeSort (le := fun i j : D.Index => decide (D.rank i ≤ D.rank j))
    (by intro a b c h k; simpa using le_trans (of_decide_eq_true h) (of_decide_eq_true k))
    (by intro a b; simpa using le_total (D.rank a) (D.rank b)) D.chosen).imp
  intro a b h
  exact of_decide_eq_true h

private def setPosition {n : Nat} (positions : Vector Nat n) (p : Fin n × Nat) : Vector Nat n :=
  positions.set p.1.val p.2 p.1.isLt

private theorem positions_fold {n : Nat} (xs : List (Fin n)) (start : Nat) (init : Vector Nat n)
    (unique : xs.Nodup) (i : Fin n) :
    ((xs.zipIdx start).foldl setPosition init)[i.val] =
      if i ∈ xs then start + xs.idxOf i else init[i.val] := by
  induction xs generalizing start init with
  | nil => simp
  | cons j xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih _ _ unique.tail]
    by_cases same : j = i
    · subst j
      simp [unique.notMem, setPosition]
    · have diff : j.val ≠ i.val := fun h => same (Fin.ext h)
      by_cases mem : i ∈ xs <;>
        simp [mem, same, Ne.symm same, setPosition, diff,
          Nat.add_comm, Nat.add_left_comm]

private def positions {n : Nat} (order : List (Fin n)) : Column n Nat :=
  ⟨order.zipIdx.foldl setPosition (Vector.replicate n order.length)⟩

private theorem positions_eq {n : Nat} (order : List (Fin n)) (unique : order.Nodup) :
    ⇑(positions order) = order.idxOf := by
  funext i
  change (order.zipIdx.foldl setPosition (Vector.replicate n order.length))[i.val] = _
  rw [positions_fold order 0 _ unique i]
  by_cases mem : i ∈ order
  · simp [mem]
  · simp [mem]

/-- The output position of a selected old index. -/
def position : D.Index → Nat := positions D.order

/-- The precomputed inverse position is the original index lookup in the packed order. -/
theorem position_eq (i : D.Index) : D.position i = D.order.idxOf i :=
  congrFun (positions_eq _ D.order_nodup) i

private theorem position_lt {i : D.Index} (h : i ∈ D.order) : D.position i < D.order.length :=
  D.position_eq i ▸ List.idxOf_lt_length_of_mem h

private theorem at_position {i : D.Index} (h : i ∈ D.order) :
    D.order[D.position i]'(D.position_lt h) = i := by
  simp only [D.position_eq, List.getElem_idxOf]

private theorem position_at (i : Nat) (hi : i < D.order.length) :
    D.position D.order[i] = i :=
  D.order_nodup.getElem_inj_iff.mp (D.at_position (List.getElem_mem hi))

private theorem earlier {i j : D.Index} (hi : i ∈ D.order) (hj : j ∈ D.order)
    (lt : D.rank i < D.rank j) : D.position i < D.position j := by
  by_contra! ge
  rcases eq_or_lt_of_le ge with eq | less
  · have same : i = j := (D.at_position hi).symm.trans
      ((by simp only [eq] : D.order[D.position i]'(D.position_lt hi) =
        D.order[D.position j]'(D.position_lt hj)).trans (D.at_position hj))
    exact (ne_of_lt lt) (congrArg D.rank same)
  · have bad := (List.pairwise_iff_getElem.mp D.order_sorted) _ _ (D.position_lt hj)
      (D.position_lt hi) less
    rw [D.at_position hj, D.at_position hi] at bad
    exact (not_le_of_gt lt) bad

private def redirect (j : Nat) : Option D.Index :=
  if h : j < D.source.records.length then some (D.representative ⟨j,h⟩) else none

variable [∀ x a t, Decidable (D.targetLeft.step x a t)] [∀ y a t, Decidable (D.targetRight.step y a t)]

private def eligible (i j : D.Index) : Prop :=
  D.rank j < D.rank i ∧ Responds D.targetLeft D.targetRight (D.key i).1 (D.key i).2
    (D.challenge i) (D.key j).1 (D.key j).2

private instance (i j : D.Index) : Decidable (D.eligible i j) := by unfold eligible; infer_instance

private def dedupReplyStep {n : Nat} (acc : Std.HashSet Nat × List (Fin n))
    (reply : Fin n) : Std.HashSet Nat × List (Fin n) :=
  if reply.val ∈ acc.1 then acc else (acc.1.insert reply.val, reply :: acc.2)

/-- Scan from the right and retain each reply at its last occurrence. -/
private def dedupReplies {n : Nat} (replies : List (Fin n)) : List (Fin n) :=
  (replies.reverse.foldl dedupReplyStep (∅, [])).2

private theorem dedupReplies_eq {n : Nat} (replies : List (Fin n)) :
    dedupReplies replies = replies.dedup := by
  suffices inv : ∀ xs : List (Fin n),
      let acc := xs.reverse.foldl dedupReplyStep (∅, [])
      (∀ i : Fin n, i.val ∈ acc.1 ↔ i ∈ xs) ∧ acc.2 = xs.dedup from (inv replies).2
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨seen, output⟩ := ih
    by_cases present : x ∈ xs
    · rw [dedupReplyStep, if_pos ((seen x).2 present), List.dedup_cons_of_mem present]
      refine ⟨fun i => (seen i).trans ?_, output⟩
      exact ⟨fun h => List.mem_cons.mpr (Or.inr h), fun h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact present
        · exact h⟩
    · rw [dedupReplyStep, if_neg (fun h => present ((seen x).1 h)),
        List.dedup_cons_of_notMem present]
      refine ⟨fun i => ?_, congrArg (List.cons x) output⟩
      rw [Std.HashSet.mem_insert, seen, List.mem_cons, beq_iff_eq, Fin.val_inj]
      exact or_congr eq_comm Iff.rfl

private def childrenFor {n : Nat} (entry : Fin n → Entry X Y A) (rep : Fin n → Fin n)
    (i : Fin n) : List (Fin n) :=
  let parent := entry i
  let redirect := fun j => if h : j < n then some (rep ⟨j, h⟩) else none
  let legal := fun j =>
    let child := entry j
    decide (child.rank < parent.rank ∧ Responds D.targetLeft D.targetRight parent.key.1
      parent.key.2 parent.challenge child.key.1 child.key.2)
  dedupReplies ((parent.replies.filterMap redirect).filter legal)

/-- Only old citations are considered. Filtering removes spurious citations
permitted by abstract validity and deduplication merges coincident reply images. -/
def children : D.Index → List D.Index :=
  let entry := D.projected
  D.childrenFor entry (D.representatives (List.finRange _) entry)

private theorem children_eq (i : D.Index) : D.children i =
    (((D.old i).replies.filterMap D.redirect).filter (fun j => decide (D.eligible i j))).dedup := by
  change D.childrenFor D.projected D.representative i = _
  simp only [childrenFor, dedupReplies_eq, D.projected_eq]
  rfl

/-- Every child is a redirected old citation, filtered by the selected challenge and old rank. -/
theorem children_spec (i : D.Index) : D.children i =
    ((((D.old i).replies.filterMap fun j => if h : j < D.source.records.length then
      some (D.representative ⟨j, h⟩) else none).filter fun j => decide
        (D.rank j < D.rank i ∧ Responds D.targetLeft D.targetRight (D.key i).1 (D.key i).2
          (D.challenge i) (D.key j).1 (D.key j).2))).dedup := D.children_eq i

/-- Arrays and their lookup functions shared by one packing operation. -/
private structure Prepared (n : Nat) (X Y A : Type*) where
  entry : Column n (Entry X Y A)
  rep : Column n (Fin n)
  order : List (Fin n)
  position : Column n Nat
  childCache : Array (List (Fin n))

private def prepareUsing (indices : List D.Index) (entry : Column D.source.records.length (Entry X Y A))
    (rep : Column D.source.records.length D.Index) : Prepared D.source.records.length X Y A :=
  let order := D.orderFor indices entry rep
  ⟨entry, rep, order, positions order, order.toArray.map (D.childrenFor entry rep)⟩

private def prepare : Prepared D.source.records.length X Y A :=
  let indices := List.finRange D.source.records.length
  let entry := D.projected
  D.prepareUsing indices entry (D.representatives indices entry)

private def prepareCoded (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat) :
    Prepared D.source.records.length X Y A :=
  let indices := List.finRange D.source.records.length
  let entry := D.projected
  D.prepareUsing indices entry (D.codedRepresentatives indices entry leftCode rightCode)

/-- Cached entries are in packed order. The inverse positions of discarded rows
point past the array, so only an explicit query computes their children. -/
private def childrenUsing (data : Prepared D.source.records.length X Y A) (i : D.Index) : List D.Index :=
  match data.childCache[data.position i]? with
  | some children => children
  | none => D.childrenFor data.entry data.rep i

private theorem prepared_children : D.childrenUsing D.prepare = D.children := by
  funext i
  change (match (D.order.toArray.map (D.childrenFor D.projected D.representative))[D.position i]? with
    | some children => children
    | none => D.children i) = D.children i
  rw [Array.getElem?_map, List.getElem?_toArray, D.position_eq]
  by_cases mem : i ∈ D.order
  · rw [List.getElem?_idxOf mem]; rfl
  · rw [List.idxOf_eq_length mem]; simp

private theorem child_spec {i j : D.Index} (h : j ∈ D.children i) :
    (∃ k ∈ (D.old i).replies, D.redirect k = some j) ∧ D.eligible i j := by
  simpa only [D.children_eq, List.mem_dedup, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] using h

private theorem child_lt {i j : D.Index} (h : j ∈ D.children i) : D.rank j < D.rank i :=
  (D.child_spec h).2.1

private theorem child_mem_order {i j : D.Index} (h : j ∈ D.children i) : j ∈ D.order := by
  obtain ⟨k, _, eq⟩ := (D.child_spec h).1
  unfold redirect at eq
  split at eq
  · cases eq
    exact (D.mem_order _).2 (D.representative_fixed _)
  · cases eq

private theorem include_child {i : D.Index} {k : Nat} (hk : k < D.source.records.length)
    (cited : k ∈ (D.old i).replies) (ok : D.eligible i (D.representative ⟨k,hk⟩)) :
    D.representative ⟨k,hk⟩ ∈ D.children i := by
  simp only [D.children_eq, List.mem_dedup, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
  exact ⟨⟨k, cited, by simp [redirect, hk]⟩, ok⟩

/-- A proof reference for the recurrence on the old certified depth. -/
private noncomputable def referenceHeight (i : D.Index) : Nat :=
  1 + ((D.children i).attach.map fun j => referenceHeight j.1).foldl max 0
termination_by D.rank i
decreasing_by exact D.child_lt j.2

private theorem referenceHeight_eq (i : D.Index) :
    D.referenceHeight i = 1 + ((D.children i).map D.referenceHeight).foldl max 0 := by
  rw [referenceHeight]
  simp

private def storedHeight (table : Array (Option Nat)) (i : D.Index) : Option Nat :=
  table[i.val]?.join

private def nextUsing (children : D.Index → List D.Index) (table : Array (Option Nat)) (i : D.Index) : Nat :=
  1 + ((children i).map fun j => (D.storedHeight table j).getD 0).foldl max 0

private def writeUsing (children : D.Index → List D.Index) (table : Array (Option Nat)) (i : D.Index) :
    Array (Option Nat) := table.setIfInBounds i.val (some (D.nextUsing children table i))

private def depthsUsing (children : D.Index → List D.Index) (order : List D.Index) : Array (Option Nat) :=
  order.foldl (D.writeUsing children) (Array.replicate D.source.records.length none)

private abbrev nextHeight := D.nextUsing D.children
private abbrev writeHeight := D.writeUsing D.children
private abbrev depthTable := D.depthsUsing D.children

/-- All children of a retained row occur in the already processed prefix. -/
private theorem children_in_prefix {pre rest : List D.Index} {i j : D.Index}
    (splitOrder : pre ++ i :: rest = D.order) (child : j ∈ D.children i) : j ∈ pre := by
  have mem := D.child_mem_order child
  have sorted := D.order_sorted
  rw [← splitOrder] at mem sorted
  rcases List.mem_append.1 mem with hp | hr
  · exact hp
  · obtain eq | later := List.mem_cons.1 hr
    · exact (lt_irrefl _ (eq ▸ D.child_lt child)).elim
    · have le := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1).1 j later
      exact (not_le_of_gt (D.child_lt child) le).elim

private theorem nextHeight_correct {table : Array (Option Nat)} {i : D.Index}
    (ready : ∀ j ∈ D.children i, D.storedHeight table j = some (D.referenceHeight j)) :
    D.nextHeight table i = D.referenceHeight i := by
  rw [D.referenceHeight_eq i]
  unfold nextHeight nextUsing
  congr 2
  exact List.map_congr_left fun j member => by rw [ready j member]; rfl

/-- After a prefix, exactly its slots contain their correct final depths. -/
private theorem fill_correct (rest pre : List D.Index) (splitOrder : pre ++ rest = D.order)
    (table : Array (Option Nat)) (size : table.size = D.source.records.length)
    (filled : ∀ j, D.storedHeight table j =
      if j ∈ pre then some (D.referenceHeight j) else none) :
    ∀ j, D.storedHeight (rest.foldl D.writeHeight table) j =
      if j ∈ D.order then some (D.referenceHeight j) else none := by
  induction rest generalizing pre table with
  | nil => rw [← splitOrder, List.append_nil]; exact filled
  | cons i rest ih =>
    have ready := D.nextHeight_correct (i := i) (table := table) fun j child => by
      rw [filled, if_pos (D.children_in_prefix splitOrder child)]
    apply ih (pre ++ [i]) (by simpa using splitOrder) (D.writeHeight table i) (by
      simpa only [writeHeight, writeUsing, Array.size_setIfInBounds] using size)
    intro j
    by_cases same : i = j
    · subst j
      have bound : i.val < table.size := by rw [size]; exact i.isLt
      simp [storedHeight, writeHeight, writeUsing, Array.getElem?_setIfInBounds_self_of_lt bound, ready]
    · have diff : i.val ≠ j.val := fun eq => same (Fin.ext eq)
      simpa only [storedHeight, writeHeight, writeUsing, Array.getElem?_setIfInBounds_ne diff,
        List.mem_append, List.mem_singleton, Ne.symm same, or_false] using filled j

private theorem depthTable_correct (i : D.Index) : D.storedHeight (D.depthTable D.order) i =
    if i ∈ D.order then some (D.referenceHeight i) else none := by
  apply D.fill_correct D.order [] (by simp) _ (by simp) _ i
  intro j
  simp [storedHeight, j.isLt]

/-- An arbitrary old occurrence can also be queried. Its immediate children always
belong to the table, even if that occurrence was discarded during quotienting. -/
private def cachedUsing (children : D.Index → List D.Index) (table : Array (Option Nat)) (i : D.Index) : Nat :=
  match D.storedHeight table i with
  | some depth => depth
  | none => D.nextUsing children table i

private abbrev cachedHeight := D.cachedUsing D.children

private def heightsFor (data : Prepared D.source.records.length X Y A) : D.Index → Nat :=
  let children := D.childrenUsing data
  let depths := D.depthsUsing children data.order
  D.cachedUsing children depths

def height : D.Index → Nat := D.heightsFor D.prepare

private theorem height_spec (i : D.Index) : D.height i = D.cachedHeight (D.depthTable D.order) i := by
  simp only [height, heightsFor, D.prepared_children]; rfl

private theorem height_correct (i : D.Index) : D.height i = D.referenceHeight i := by
  rw [D.height_spec]; unfold cachedHeight cachedUsing
  rw [D.depthTable_correct]
  by_cases mem : i ∈ D.order
  · simp [mem]
  · rw [if_neg mem]
    exact D.nextHeight_correct fun j member => by
      rw [D.depthTable_correct, if_pos (D.child_mem_order member)]

theorem height_eq (i : D.Index) :
    D.height i = 1 + ((D.children i).map D.height).foldl max 0 := by
  rw [D.height_correct, D.referenceHeight_eq i]
  congr 2
  exact List.map_congr_left fun j _ => (D.height_correct j).symm

private theorem maximum_le (xs : List Nat) (z b : Nat) (hz : z ≤ b) (h : ∀ x ∈ xs, x ≤ b) :
    xs.foldl max z ≤ b := by
  induction xs generalizing z with
  | nil => exact hz
  | cons a xs ih => exact ih _ (max_le hz (h a (by simp))) (fun x hx => h x (by simp [hx]))

private theorem start_le_max (xs : List Nat) (z : Nat) : z ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => exact le_trans (le_max_left _ _) (ih _)

private theorem mem_le_max {x : Nat} (xs : List Nat) (z : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => cases hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_trans (le_max_right _ _) (start_le_max xs _)
    · exact ih _ h

private theorem child_height_lt {i j : D.Index} (h : j ∈ D.children i) : D.height j < D.height i := by
  rw [D.height_eq i]
  have le := mem_le_max ((D.children i).map D.height) 0 (List.mem_map_of_mem h (f := D.height))
  omega

theorem height_le {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U) (i : D.Index) :
    D.height i ≤ D.rank i := by
  induction i using (measure D.rank).wf.induction with
  | h i ih =>
    have pos : 0 < D.rank i := (valid.1 _ i.isLt).1
    rw [D.height_eq]
    have bound := maximum_le ((D.children i).map D.height) 0 (D.rank i - 1) (Nat.zero_le _) (by
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have lt := D.child_lt hj
      have le := ih j lt
      omega)
    omega

private def makeRow (data : Prepared D.source.records.length X Y A) (depth : D.Index → Nat)
    (i : D.Index) : Record X Y A :=
  let entry := data.entry i
  ⟨entry.key.1, entry.key.2, entry.challenge, (D.childrenUsing data i).map data.position, depth i⟩

/-- One emitted row, with the chosen challenge and its exact redirected depth. -/
def row (i : D.Index) : Record X Y A :=
  let data := D.prepare
  D.makeRow data (D.heightsFor data) i

/-- Array reads and cached child indices recover the selected source fields. -/
theorem row_fields (i : D.Index) : D.row i =
    ⟨(D.key i).1, (D.key i).2, D.challenge i, (D.children i).map D.position, D.height i⟩ := by
  change Record.mk (D.projected i).key.1 (D.projected i).key.2 (D.projected i).challenge
    ((D.childrenUsing D.prepare i).map D.position) (D.height i) = _
  rw [D.prepared_children, D.projected_eq]

private def rowsFor (data : Prepared D.source.records.length X Y A) : List (Record X Y A) :=
  let children := D.childrenUsing data
  let depths := D.depthsUsing children data.order
  data.order.map (D.makeRow data (D.cachedUsing children depths))

def rows : List (Record X Y A) := D.rowsFor D.prepare

private def packUsing (data : Prepared D.source.records.length X Y A)
    (rootInRange : D.source.root < D.source.records.length) : SpoilerGraph X Y A :=
  ⟨D.rowsFor data, data.position (data.rep ⟨_,rootInRange⟩)⟩

/-- Pack using only equality on the coordinates. Naming distinct coordinates for
representative selection can take quadratically many comparisons. -/
def pack (rootInRange : D.source.root < D.source.records.length) : SpoilerGraph X Y A :=
  D.packUsing D.prepare rootInRange

/-- Pack with caller-supplied injective coordinate codes. The codes are computed
once per old row, and representative selection uses a hash map of code pairs. -/
def packCoded (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat)
    (rootInRange : D.source.root < D.source.records.length) : SpoilerGraph X Y A :=
  D.packUsing (D.prepareCoded leftCode rightCode) rootInRange

/-- Coded and equality-only packing produce identical records and root. -/
theorem packCoded_eq (leftCode : X ↪ Nat) (rightCode : Y ↪ Nat)
    (rootInRange : D.source.root < D.source.records.length) :
    D.packCoded leftCode rightCode rootInRange = D.pack rootInRange := by
  have reps : D.codedRepresentatives (List.finRange _) D.projected leftCode rightCode =
      D.representatives (List.finRange _) D.projected := by
    suffices h : ∀ (left right : Column D.source.records.length D.Index),
        (∀ i, left i = right i) → left = right from h _ _ (D.representativeCoded_eq leftCode rightCode)
    intro ⟨left⟩ ⟨right⟩ eq
    congr 1
    exact Vector.ext fun i bound => eq ⟨i, bound⟩
  simp only [packCoded, pack, prepareCoded, prepare, reps]

private theorem rows_eq : D.rows = D.order.map D.row := rfl

private theorem row_position_lt {i : D.Index} (hi : i ∈ D.order) : D.position i < D.rows.length := by
  simpa only [D.rows_eq, List.length_map] using D.position_lt hi

private theorem row_position {i : D.Index} (hi : i ∈ D.order) :
    D.rows[D.position i]'(D.row_position_lt hi) = D.row i := by
  simp only [D.rows_eq, List.getElem_map, D.at_position hi]

private theorem row_position? {i : D.Index} (hi : i ∈ D.order) :
    D.rows[D.position i]? = some (D.row i) := by
  rw [List.getElem?_eq_getElem (D.row_position_lt hi), D.row_position hi]

private theorem row_cites {i j : D.Index} (h : j ∈ D.children i) :
    SpoilerGraph.Cites D.rows (D.row i) (D.key j).1 (D.key j).2 := by
  have mem := D.child_mem_order h
  refine ⟨D.position j, by rw [D.row_fields]; exact List.mem_map_of_mem h, D.row_position_lt mem, ?_, ?_⟩ <;>
    rw [D.row_position mem, D.row_fields]

private theorem lift_citation {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U)
    {i : D.Index} {u : L} {v : R} (cites : SpoilerGraph.Cites D.source.records (D.old i) u v)
    (legal : Responds D.targetLeft D.targetRight (D.key i).1 (D.key i).2
      (D.challenge i) (D.left u) (D.right v)) :
    SpoilerGraph.Cites D.rows (D.row i) (D.left u) (D.right v) := by
  obtain ⟨k, cited, bound, l, r⟩ := cites
  let j : D.Index := ⟨k,bound⟩
  have keyEq : D.key (D.representative j) = (D.left u, D.right v) :=
    (D.representative_key j).trans (Prod.ext (congrArg D.left l) (congrArg D.right r))
  have lt : D.rank j < D.rank i := ((valid.1 i i.isLt).2.1 k cited).choose_spec.2
  have ok : D.eligible i (D.representative j) := ⟨lt_of_le_of_lt
    (D.representative_rank_le (i := j) rfl) lt, by rw [keyEq]; exact legal⟩
  have h := D.row_cites (D.include_child bound cited ok)
  rwa [keyEq] at h

private theorem covers {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U)
    (leftImage : ExactImage T D.targetLeft D.left) (rightImage : ExactImage U D.targetRight D.right)
    (i : D.Index) : SpoilerGraph.Covers D.targetLeft D.targetRight D.rows (D.row i) := by
  rw [D.row_fields i]
  have oldCover : SpoilerGraph.Covers T U D.source.records (D.old i) := (valid.1 i i.isLt).2.2
  cases hc : (D.old i).challenge with
  | left a u =>
    have mapped : D.challenge i = .left a (D.left u) := by simp [challenge, hc]
    have real := oldCover.1 a u hc
    constructor
    · intro b t eq
      change D.challenge i = _ at eq
      rw [mapped] at eq
      cases eq
      refine ⟨(leftImage _ _ _).2 ⟨u, real.1, rfl⟩, fun y step => ?_⟩
      obtain ⟨v, hv, rfl⟩ := (rightImage _ _ _).1 step
      simpa only [D.row_fields i] using
        D.lift_citation valid (real.2 v hv) (by rw [mapped]; exact ⟨rfl, step⟩)
    · intro b t eq; change D.challenge i = _ at eq; rw [mapped] at eq; cases eq
  | right a v =>
    have mapped : D.challenge i = .right a (D.right v) := by simp [challenge, hc]
    have real := oldCover.2 a v hc
    constructor
    · intro b t eq; change D.challenge i = _ at eq; rw [mapped] at eq; cases eq
    · intro b t eq
      change D.challenge i = _ at eq
      rw [mapped] at eq
      cases eq
      refine ⟨(rightImage _ _ _).2 ⟨v, real.1, rfl⟩, fun x step => ?_⟩
      obtain ⟨u, hu, rfl⟩ := (leftImage _ _ _).1 step
      simpa only [D.row_fields i] using
        D.lift_citation valid (real.2 u hu) (by rw [mapped]; exact ⟨rfl, step⟩)

private theorem validAt {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U)
    (leftImage : ExactImage T D.targetLeft D.left) (rightImage : ExactImage U D.targetRight D.right)
    {i : D.Index} (hi : i ∈ D.order) :
    SpoilerGraph.ValidAt D.targetLeft D.targetRight D.rows (D.position i) (D.row i) := by
  refine ⟨?_, ?_, D.covers valid leftImage rightImage i⟩
  · change 0 < D.height i; rw [D.height_eq]; omega
  · intro k hk
    rw [D.row_fields i] at hk
    change k ∈ (D.children i).map D.position at hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    have mem := D.child_mem_order hj
    exact ⟨D.row_position_lt mem, D.earlier mem hi (D.child_lt hj),
      by rw [D.row_position mem]; exact D.child_height_lt hj⟩

private theorem row_unique_replies (i : D.Index) : (D.row i).replies.Nodup := by
  rw [D.row_fields i]
  change ((D.children i).map D.position).Nodup
  have unique : (D.children i).Nodup := by rw [D.children_eq]; exact List.nodup_dedup _
  apply List.Nodup.map_on _ unique
  intro j hj k hk eq
  exact (List.idxOf_inj (D.child_mem_order (i := i) hj)).mp
    (by change D.position j = D.position k at eq; simpa only [D.position_eq] using eq)

private theorem row_legal {i : D.Index} {n : Nat} (h : n ∈ (D.row i).replies) :
    ∃ b : n < D.rows.length, Responds D.targetLeft D.targetRight (D.row i).left (D.row i).right
      (D.row i).challenge D.rows[n].left D.rows[n].right := by
  rw [D.row_fields i] at h
  change n ∈ (D.children i).map D.position at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have mem := D.child_mem_order hj
  refine ⟨D.row_position_lt mem, ?_⟩
  rw [D.row_position mem, D.row_fields i, D.row_fields j]
  exact (D.child_spec hj).2.2

private theorem row_depth (i : D.Index) : (D.row i).depth =
    1 + ((D.row i).replies.map fun j => ((D.rows[j]?).map Record.depth).getD 0).foldl max 0 := by
  rw [D.row_fields i]
  change D.height i = 1 + (((D.children i).map D.position).map _).foldl max 0
  rw [D.height_eq i, List.map_map]
  congr 2
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_apply, D.row_position? (D.child_mem_order hj), Option.map_some,
    Option.getD_some]
  rfl

private theorem all_rows {P : Nat → Record X Y A → Prop}
    (h : ∀ i ∈ D.order, P (D.position i) (D.row i)) (k : Nat) (hk : k < D.rows.length) :
    P k D.rows[k] := by
  have bound : k < D.order.length := by simpa only [D.rows_eq, List.length_map] using hk
  have pr := h D.order[k] (List.getElem_mem bound)
  simpa only [D.position_at k bound, D.rows_eq, List.getElem_map] using pr

private theorem row_keys : (D.rows.map fun r => (r.left, r.right)).Nodup := by
  change ((D.order.map D.row).map _).Nodup
  rw [List.map_map]
  apply List.Nodup.map_on _ D.order_nodup
  intro i hi j hj eq
  have keys : D.key i = D.key j := by simpa only [Function.comp_apply, D.row_fields] using eq
  exact ((D.mem_order i).1 hi).symm.trans ((D.representative_congr keys).trans ((D.mem_order j).1 hj))

/-- Each original pair's image occurs, with the selected representative's actual challenge. -/
theorem representative_record (i : D.Index) :
    ∃ k : Nat, D.rows[k]? = some (D.row (D.representative i)) :=
  ⟨_, D.row_position? ((D.mem_order _).2 (D.representative_fixed i))⟩

/-- Every output row is the mapped challenge of a chosen old occurrence. Each emitted
citation comes from a particular original citation of that very occurrence. -/
theorem row_origin (k : Nat) (hk : k < D.rows.length) :
    ∃ i : D.Index, D.representative i = i ∧ D.rows[k] = D.row i ∧
      ∀ n ∈ D.rows[k].replies, ∃ j : D.Index, j.val ∈ (D.old i).replies ∧
        D.rows[n]? = some (D.row (D.representative j)) := by
  apply D.all_rows (P := fun _ r => ∃ i : D.Index, D.representative i = i ∧ r = D.row i ∧
    ∀ n ∈ r.replies, ∃ j : D.Index, j.val ∈ (D.old i).replies ∧
      D.rows[n]? = some (D.row (D.representative j))) _ k hk
  intro i mem
  refine ⟨i, (D.mem_order i).1 mem, rfl, ?_⟩
  rintro n cited
  rw [D.row_fields i] at cited
  obtain ⟨child, member, rfl⟩ := List.mem_map.1 cited
  obtain ⟨j, oldCited, redirected⟩ := (D.child_spec member).1
  unfold redirect at redirected
  split at redirected
  next bound =>
    cases redirected
    exact ⟨⟨j,bound⟩, oldCited, D.row_position? (D.child_mem_order member)⟩
  next => cases redirected

theorem pack_root_lt (h : D.source.root < D.source.records.length) :
    (D.pack h).root < (D.pack h).records.length :=
  D.row_position_lt ((D.mem_order _).2 (D.representative_fixed _))

theorem pack_exact {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U)
    (leftImage : ExactImage T D.targetLeft D.left) (rightImage : ExactImage U D.targetRight D.right) :
    Exact D.targetLeft D.targetRight (D.pack valid.2) where
  valid := ⟨D.all_rows (fun _ mem => D.validAt valid leftImage rightImage mem), D.pack_root_lt _⟩
  keys := D.row_keys
  replies := D.all_rows (P := fun _ r => r.replies.Nodup) (fun i _ => D.row_unique_replies i)
  legal := D.all_rows (P := fun _ r => ∀ j ∈ r.replies, ∃ hj : j < D.rows.length,
    Responds D.targetLeft D.targetRight r.left r.right r.challenge D.rows[j].left D.rows[j].right)
      (fun _ _ _ h => D.row_legal h)
  depth := D.all_rows (P := fun _ r => r.depth =
    1 + (r.replies.map (fun j => ((D.rows[j]?).map Record.depth).getD 0)).foldl max 0)
      (fun i _ => D.row_depth i)

theorem root_record (h : D.source.root < D.source.records.length) :
    (D.pack h).records[(D.pack h).root]'(D.pack_root_lt h) = D.row (D.representative ⟨_, h⟩) :=
  D.row_position ((D.mem_order _).2 (D.representative_fixed _))

theorem root_key (h : D.source.root < D.source.records.length) :
    let r := (D.pack h).records[(D.pack h).root]'(D.pack_root_lt h)
    (r.left, r.right) = (D.left D.source.records[D.source.root].left,
      D.right D.source.records[D.source.root].right) := by
  dsimp only; rw [D.root_record, D.row_fields]
  exact D.representative_key _

theorem root_depth_le {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U) :
    ((D.pack valid.2).records[(D.pack valid.2).root]'(D.pack_root_lt _)).depth ≤
      (D.source.records[D.source.root]'valid.2).depth := by
  rw [D.root_record]
  exact le_trans (D.height_le valid _) (D.representative_rank_le (i := ⟨_,valid.2⟩) rfl)

/-- The packed witness separates the images of the actual old root at the new root's depth. -/
theorem root_apartAt {T : LTS L A} {U : LTS R A} (valid : D.source.Valid T U)
    (leftImage : ExactImage T D.targetLeft D.left) (rightImage : ExactImage U D.targetRight D.right) :
    ApartAt D.targetLeft D.targetRight
      ((D.pack valid.2).records[(D.pack valid.2).root]'(D.pack_root_lt _)).depth
      (D.left (D.source.records[D.source.root]'valid.2).left)
      (D.right (D.source.records[D.source.root]'valid.2).right) := by
  have eq := D.root_key valid.2
  have sep := (D.pack_exact valid leftImage rightImage).valid.apartAt
  rw [← Prod.mk.inj eq |>.1, ← Prod.mk.inj eq |>.2]
  exact sep

theorem record_count_le (h : D.source.root < D.source.records.length) :
    (D.pack h).records.length ≤ D.source.records.length := by
  change (D.order.map D.row).length ≤ _
  rw [List.length_map, D.order_perm.length_eq]
  exact (List.length_filter_le _ _).trans (List.length_finRange ▸ le_rfl)

private theorem row_citation_count (i : D.Index) : (D.row i).replies.length ≤ (D.old i).replies.length := by
  rw [D.row_fields i]
  change ((D.children i).map D.position).length ≤ _
  rw [List.length_map, D.children_eq]
  exact (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans
    (List.length_filterMap_le _ _))

private theorem sum_map_mono {α : Type*} (xs : List α) (f g : α → Nat) (le : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (le x) ih

private theorem sum_map_filter_le {α : Type*} (xs : List α) (keep : α → Bool) (f : α → Nat) :
    ((xs.filter keep).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

/-- Counts logical citations, i.e. the sum of the individual record lengths.
Overlapping physical windows in a serialized reply buffer can share entries. -/
theorem citation_count_le (h : D.source.root < D.source.records.length) :
    ((D.pack h).records.map (fun r => r.replies.length)).sum ≤
      (D.source.records.map (fun r => r.replies.length)).sum := by
  let cost (i : D.Index) := (D.old i).replies.length
  change ((D.order.map D.row).map (fun r => r.replies.length)).sum ≤ _
  rw [List.map_map]
  calc
    _ ≤ (D.order.map cost).sum := sum_map_mono _ _ _ (D.row_citation_count)
    _ = (D.chosen.map cost).sum := (D.order_perm.map cost).sum_eq
    _ ≤ ((List.finRange _).map cost).sum := sum_map_filter_le _ _ _
    _ = _ := congrArg List.sum (List.ofFn_eq_map.symm.trans
      (List.ofFn_getElem_eq_map D.source.records (fun r => r.replies.length)))

end Repacking
end Issy.Bisimulation.Quotient

/-- info: 'Issy.Bisimulation.Quotient.Exact.cites_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Exact.cites_iff

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_key

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_rank_le

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_earliest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_earliest

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_congr

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representativeCoded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representativeCoded_eq

/-- info: 'Issy.Bisimulation.Quotient.Repacking.height_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.height_eq

/-- info: 'Issy.Bisimulation.Quotient.Repacking.height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.height_le

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_record

/-- info: 'Issy.Bisimulation.Quotient.Repacking.row_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.row_origin

/-- info: 'Issy.Bisimulation.Quotient.Repacking.pack_root_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.pack_root_lt

/-- info: 'Issy.Bisimulation.Quotient.Repacking.pack_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.pack_exact

/-- info: 'Issy.Bisimulation.Quotient.Repacking.packCoded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.packCoded_eq

/-- info: 'Issy.Bisimulation.Quotient.Repacking.root_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.root_record

/-- info: 'Issy.Bisimulation.Quotient.Repacking.root_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.root_key

/-- info: 'Issy.Bisimulation.Quotient.Repacking.root_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.root_depth_le

/-- info: 'Issy.Bisimulation.Quotient.Repacking.root_apartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.root_apartAt

/-- info: 'Issy.Bisimulation.Quotient.Repacking.record_count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.record_count_le

/-- info: 'Issy.Bisimulation.Quotient.Repacking.citation_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.citation_count_le

/-- info: 'Issy.Bisimulation.Quotient.Repacking.row_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.row_fields

/-- info: 'Issy.Bisimulation.Quotient.Repacking.representative_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.representative_spec

/-- info: 'Issy.Bisimulation.Quotient.Repacking.order_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.order_spec

/-- info: 'Issy.Bisimulation.Quotient.Repacking.position_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.position_eq

/-- info: 'Issy.Bisimulation.Quotient.Repacking.children_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Repacking.children_spec

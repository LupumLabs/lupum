import Issy.Bisimulation.Native
import Issy.Bisimulation.Quotient
import Issy.Bisimulation.ReplyWindows

/-! Native reply-window lower bounds, forced challenges, and an arbitrary
nonempty set family realized by a fixed five-state left system. Native
acceptance alone supplies semantic validity. Claims about permutations also
state the physical-window or exact-graph premises that they use. -/

namespace Issy.Bisimulation.ReplyEmbedding

open MinervaOrder.Spine
open Aeneas Aeneas.Std Aeneas.Std.Result WP
open Quotient.ReplyWindow

private theorem map_window {w r : List α} (h : ExactWindow w r) (f : α → β) :
    ExactWindow (w.map f) (r.map f) := by
  obtain ⟨_, sub, perm⟩ := exactWindow_iff_infix.mp h
  exact ExactWindow.of_infix (sub.map f) (perm.map f)

private theorem window_subset {w r : List α} (h : ExactWindow w r) : r ⊆ w := by
  obtain ⟨_, sub, perm⟩ := exactWindow_iff_infix.mp h
  exact fun _ hx => sub.subset (perm.symm.subset hx)

private theorem filterMap_window {w r : List α} (h : ExactWindow w r) (f : α → Option β) :
    ExactWindow (w.filterMap f) (r.filterMap f) := by
  obtain ⟨_, sub, perm⟩ := exactWindow_iff_infix.mp h
  exact ExactWindow.of_infix (sub.filterMap f) (perm.filterMap f)

/-- Decode physical indices by any record naming scheme. Unused cells may
carry arbitrary values; the theorem counts them at their full raw cost. -/
theorem decoded_window_infix (raw : List Usize) (c : Native.Chal) (decode : ℕ → α) :
    (Native.window raw c).map decode <:+: (raw.map (·.val)).map decode := by
  have h := (List.take_prefix c.replies_len.val (raw.drop c.replies_start.val)).isInfix.trans
    (List.drop_suffix c.replies_start.val raw).isInfix
  exact (h.map (fun v : Usize => v.val)).map decode

/-- The denoted reply list of every decoded native record has its exact
physical window, for any input, including unused and out-of-range cells. -/
theorem native_graph_window (rows : List Native.Chal) (raw : List Usize) (root : Usize)
    (i : Fin (Native.toGraph rows raw root).records.length) :
    ExactWindow (raw.map (·.val)) (Native.toGraph rows raw root).records[i.val].replies := by
  have hi : i.val < rows.length := by simpa only [Native.toGraph_length] using i.isLt
  rw [Native.getElem_toGraph rows raw root hi]
  have block : Native.window raw rows[i.val] <:+: raw.map (·.val) := by
    simpa using decoded_window_infix raw rows[i.val] id
  exact ExactWindow.of_infix block (List.Perm.refl _)

/-- If the designated leaf rows need at least k cells in isolation, and every
one of the specified distinct nonleaf keys occurs in a native window, those
two costs add in every raw word, even with interleaving and unused storage. -/
theorem native_raw_lower [DecidableEq α] (raw : List Usize) (decode : ℕ → α)
    (isLeaf : α → Bool) (family : Set (List α)) (charged : Finset α) (k : ℕ)
    (onlyLeaves : ∀ r ∈ family, ∀ a ∈ r, isLeaf a)
    (leafRows : ∀ r ∈ family, ∃ c : Native.Chal, ((Native.window raw c).map decode).Perm r)
    (leafLower : ∀ w, (∀ r ∈ family, ExactWindow w r) → k ≤ w.length)
    (outside : ∀ a ∈ charged, isLeaf a = false)
    (occurs : ∀ a ∈ charged, ∃ c : Native.Chal, a ∈ (Native.window raw c).map decode) :
    k + charged.card ≤ raw.length := by
  let w := (raw.map (·.val)).map decode
  have hl : k ≤ (w.filter isLeaf).length := leafLower _ (by
    intro r hr
    obtain ⟨c, perm⟩ := leafRows r hr
    have base : ExactWindow w r := ExactWindow.of_infix (decoded_window_infix raw c decode) perm
    simpa only [List.filter_eq_self.mpr (onlyLeaves r hr)] using base.filter isLeaf)
  have subset : charged ⊆ (w.filter (!isLeaf ·)).toFinset := by
    intro a ha
    obtain ⟨c, hc⟩ := occurs a ha
    have aw : a ∈ w := (decoded_window_infix raw c decode).subset hc
    simp [aw, outside a ha]
  have hc := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  have total := List.length_eq_length_filter_add (l := w) isLeaf
  have len : w.length = raw.length := by simp [w]
  omega

/-- A valid record cannot cite a bisimilar pair, wherever the record sits. -/
theorem no_bisimilar_citation {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (valid : G.Valid T U) {r : Record X Y A} {x : X} {y : Y}
    (citation : SpoilerGraph.Cites G.records r x y) : ¬Bisimilar T U x y := by
  obtain ⟨j, _, hj, hl, hr⟩ := citation
  have apart := SpoilerGraph.apartAt_of_validAt G.records valid.1 j hj
  simpa only [hl, hr] using apart.apart.not_bisimilar

/-- The defending side can match this move into a bisimilar pair. -/
def BisimilarReply (T : LTS X A) (U : LTS Y A) (x : X) (y : Y) : Challenge X Y A → Prop
  | .left a t => ∃ v, U.step y a v ∧ Bisimilar T U t v
  | .right a t => ∃ u, T.step x a u ∧ Bisimilar T U u t

/-- A valid Spoiler move in either orientation has no bisimilar defender. -/
theorem no_bisimilar_reply {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (valid : G.Valid T U) (i : Fin G.records.length) :
    ¬ BisimilarReply T U G.records[i.val].left G.records[i.val].right G.records[i.val].challenge := by
  have covers := (valid.1 i.val i.isLt).2.2
  cases hc : G.records[i.val].challenge with
  | left a t =>
    rintro ⟨v, hv, same⟩
    exact no_bisimilar_citation valid (((covers.1 a t hc).2 v) hv) same
  | right a t =>
    rintro ⟨u, hu, same⟩
    exact no_bisimilar_citation valid (((covers.2 a t hc).2 u) hu) same

private theorem valid_of_accepted (left right : Slice Native.Rel) (rows : Slice Native.Chal)
    (raw : Slice Usize) (root depth : Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right rows raw root =
      ok (issy.bisimulation.Verdict.Apart depth)) :
    (Native.toGraph rows.val raw.val root).Valid (Native.machine left.val) (Native.machine right.val) := by
  have hs := Native.check_parts_spec left right rows raw root
  unfold issy.bisimulation.spoiler_check_extraction_root at accepted
  rw [accepted, spec_ok] at hs
  exact (hs depth rfl).choose_spec.1

/-- For either orientation, any purported alternative with a bisimilar reply
is excluded by acceptance of the shipped entry point. -/
theorem accepted_no_bisimilar_reply (left right : Slice Native.Rel) (rows : Slice Native.Chal)
    (raw : Slice Usize) (root depth : Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right rows raw root =
      ok (issy.bisimulation.Verdict.Apart depth))
    (i : Fin (Native.toGraph rows.val raw.val root).records.length) :
    ¬ BisimilarReply (Native.machine left.val) (Native.machine right.val)
      (Native.toGraph rows.val raw.val root).records[i.val].left
      (Native.toGraph rows.val raw.val root).records[i.val].right
      (Native.toGraph rows.val raw.val root).records[i.val].challenge :=
  no_bisimilar_reply (valid_of_accepted left right rows raw root depth accepted) i

/-- If every competing move admits a bisimilar defender, all valid
certificates for a pair choose its single remaining left challenge. -/
theorem forced_left_of_backups {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (valid : G.Valid T U) (i : Fin G.records.length) (label : A) (target : X)
    (otherLeft : ∀ a x, T.step G.records[i.val].left a x →
      (a ≠ label ∨ x ≠ target) → ∃ y, U.step G.records[i.val].right a y ∧ Bisimilar T U x y)
    (anyRight : ∀ a y, U.step G.records[i.val].right a y →
      ∃ x, T.step G.records[i.val].left a x ∧ Bisimilar T U x y) :
    G.records[i.val].challenge = .left label target := by
  have cover := (valid.1 i.val i.isLt).2.2
  cases h : G.records[i.val].challenge with
  | left a x =>
    obtain ⟨step, all⟩ := cover.1 a x h
    by_cases ha : a = label
    · by_cases hx : x = target
      · simp [ha, hx]
      · obtain ⟨y, hy, heq⟩ := otherLeft a x step (Or.inr hx)
        exact (no_bisimilar_citation valid (all y hy) heq).elim
    · obtain ⟨y, hy, heq⟩ := otherLeft a x step (Or.inl ha)
      exact (no_bisimilar_citation valid (all y hy) heq).elim
  | right a y =>
    obtain ⟨step, all⟩ := cover.2 a y h
    obtain ⟨x, hx, heq⟩ := anyRight a y step
    exact (no_bisimilar_citation valid (all x hx) heq).elim

/-- The forced-move principle applies to the actual extracted checker on all
accepted inputs and every record; no locally assumed graph validity. -/
theorem accepted_forced_left (left right : Slice Native.Rel) (rows : Slice Native.Chal)
    (raw : Slice Usize) (root depth : Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right rows raw root =
      ok (issy.bisimulation.Verdict.Apart depth))
    (i : Fin (Native.toGraph rows.val raw.val root).records.length) (label target : ℕ)
    (otherLeft : ∀ a x, (Native.machine left.val).step
      (Native.toGraph rows.val raw.val root).records[i.val].left a x →
      (a ≠ label ∨ x ≠ target) → ∃ y, (Native.machine right.val).step
        (Native.toGraph rows.val raw.val root).records[i.val].right a y ∧
        Bisimilar (Native.machine left.val) (Native.machine right.val) x y)
    (anyRight : ∀ a y, (Native.machine right.val).step
      (Native.toGraph rows.val raw.val root).records[i.val].right a y →
      ∃ x, (Native.machine left.val).step
        (Native.toGraph rows.val raw.val root).records[i.val].left a x ∧
        Bisimilar (Native.machine left.val) (Native.machine right.val) x y) :
    (Native.toGraph rows.val raw.val root).records[i.val].challenge = .left label target := by
  exact forced_left_of_backups (valid_of_accepted left right rows raw root depth accepted)
    i label target otherLeft anyRight

open Quotient

/-- The ordered state pair at a cited index, with no value for an out-of-range cell. -/
def recordKey (G : SpoilerGraph X Y A) (j : ℕ) : Option (X × Y) :=
  (G.records[j]?).map fun r => (r.left, r.right)

private theorem recordKey_at {G : SpoilerGraph X Y A} {j : ℕ} (hj : j < G.records.length) :
    recordKey G j = some (G.records[j].left, G.records[j].right) := by
  simp [recordKey, List.getElem?_eq_getElem hj]

variable {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}

/-- In every exact graph, the physical window for a row is, after decoding,
a permutation of the actual reply-pair list. This includes arbitrary record
orders, arbitrary order inside a window, and words with extra unused cells. -/
theorem reply_key_window (checked : Exact T U G) (i : Fin G.records.length)
    {raw : List ℕ} (physical : ExactWindow raw G.records[i.val].replies) (keys : List (X × Y))
    (distinct : keys.Nodup) (complete : ∀ p : X × Y, p ∈ keys ↔
      Responds T U G.records[i.val].left G.records[i.val].right G.records[i.val].challenge p.1 p.2) :
    ExactWindow (raw.map (recordKey G)) (keys.map some) := by
  have bounded := (checked.valid.1 i.val i.isLt).2.1
  have injective : ∀ j ∈ G.records[i.val].replies, ∀ k ∈ G.records[i.val].replies,
      recordKey G j = recordKey G k → j = k := by
    intro j hj k hk eq
    have jlt := (bounded j hj).choose
    have klt := (bounded k hk).choose
    rw [recordKey_at jlt, recordKey_at klt, Option.some.injEq] at eq
    exact (checked.keys.getElem_inj_iff (hi := by simpa using jlt) (hj := by simpa using klt)).1
      (by simpa only [List.getElem_map] using eq)
  have perm : (G.records[i.val].replies.map (recordKey G)).Perm (keys.map some) := by
    apply (List.perm_ext_iff_of_nodup ((checked.replies i.val i.isLt).map_on injective)
      (distinct.map (Option.some_injective _))).2
    intro p
    constructor
    · intro hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      obtain ⟨jlt, valid⟩ := checked.legal i.val i.isLt j hj
      rw [recordKey_at jlt]
      exact List.mem_map_of_mem ((complete _).2 valid)
    · intro hp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, hj, jlt, ex, ey⟩ := (checked.cites_iff i.val i.isLt x y).2 ((complete _).1 hxy)
      exact List.mem_map.mpr ⟨j, hj, by rw [recordKey_at jlt, ex, ey]⟩
  obtain ⟨w, hw, p⟩ := exactWindow_iff_infix.mp (map_window physical (recordKey G))
  exact ExactWindow.of_infix hw (p.trans perm)

namespace Family

open MinervaOrder.Spine Quotient.ReplyWindow

inductive LeftState | dead | bad | parent | backup | root
  deriving DecidableEq
inductive RightState (I Y : Type*) | leaf (y : Y) | parent (i : I) | root
  deriving DecidableEq
inductive Label | marker | children | top
  deriving DecidableEq

inductive LeftStep : LeftState → Label → LeftState → Prop
  | marker : LeftStep .bad .marker .dead
  | childrenBad : LeftStep .parent .children .bad
  | childrenDead : LeftStep .parent .children .dead
  | backupDead : LeftStep .backup .children .dead
  | topParent : LeftStep .root .top .parent
  | topBackup : LeftStep .root .top .backup

inductive RightStep (F : I → Y → Prop) : RightState I Y → Label → RightState I Y → Prop
  | children (i y) (h : F i y) : RightStep F (.parent i) .children (.leaf y)
  | top (i) : RightStep F .root .top (.parent i)

def left : LTS LeftState Label := ⟨LeftStep⟩
def right (F : I → Y → Prop) : LTS (RightState I Y) Label := ⟨RightStep F⟩

inductive Backup : LeftState → RightState I Y → Prop
  | leaf (y) : Backup .dead (.leaf y)
  | parent (i) : Backup .backup (.parent i)

theorem backup_bisimulation {F : I → Y → Prop} (nonempty : ∀ i, ∃ y, F i y) :
    Bisimulation left (right F) Backup := by
  constructor
  · intro p q related a t h
    change LeftStep p a t at h
    cases related with
    | leaf y => cases h
    | parent i =>
      cases h
      obtain ⟨y, hy⟩ := nonempty i
      exact ⟨_, RightStep.children i y hy, .leaf y⟩
  · intro q p related a t h
    change Backup p q at related
    change RightStep F q a t at h
    cases related with
    | leaf y => cases h
    | parent i =>
      cases h with
      | children _ y _ => exact ⟨_, LeftStep.backupDead, Backup.leaf y⟩

variable {F : I → Y → Prop} {G : SpoilerGraph LeftState (RightState I Y) Label}

theorem root_move [Nonempty I] (nonempty : ∀ i, ∃ y, F i y) (valid : G.Valid left (right F))
    (j : Fin G.records.length) (hl : G.records[j.val].left = .root)
    (hr : G.records[j.val].right = .root) : G.records[j.val].challenge = .left .top .parent := by
  apply forced_left_of_backups valid
  · intro a x h diff
    rw [hl] at h
    change LeftStep .root a x at h
    cases h with
    | topParent => simp at diff
    | topBackup =>
      obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨_, hr ▸ RightStep.top i, Backup, backup_bisimulation nonempty, Backup.parent i⟩
  · intro a y h
    rw [hr] at h
    change RightStep F .root a y at h
    cases h with
    | top i =>
      exact ⟨_, hl ▸ LeftStep.topBackup, Backup, backup_bisimulation nonempty, Backup.parent i⟩

theorem parent_move (nonempty : ∀ i, ∃ y, F i y) (valid : G.Valid left (right F))
    (j : Fin G.records.length) (i : I) (hl : G.records[j.val].left = .parent)
    (hr : G.records[j.val].right = .parent i) :
    G.records[j.val].challenge = .left .children .bad := by
  apply forced_left_of_backups valid
  · intro a x h diff
    rw [hl] at h
    change LeftStep .parent a x at h
    cases h with
    | childrenBad => simp at diff
    | childrenDead =>
      obtain ⟨y, hy⟩ := nonempty i
      exact ⟨_, hr ▸ RightStep.children i y hy, Backup, backup_bisimulation nonempty, Backup.leaf y⟩
  · intro a y h
    rw [hr] at h
    change RightStep F (.parent i) a y at h
    cases h with
    | children _ y _ =>
      exact ⟨_, hl ▸ LeftStep.childrenDead, Backup, backup_bisimulation nonempty, Backup.leaf y⟩

/-- Each required parent and every corresponding leaf citation must be
reachable from the designated root in every valid graph, whatever its order
and the record depths. -/
theorem all_forced [Nonempty I] (nonempty : ∀ i, ∃ y, F i y) (valid : G.Valid left (right F))
    (j : Fin G.records.length) (hl : G.records[j.val].left = .root)
    (hr : G.records[j.val].right = .root) (i : I) :
    ∃ p : Fin G.records.length, p.val ∈ G.records[j.val].replies ∧
      G.records[p.val].left = .parent ∧ G.records[p.val].right = .parent i ∧
      G.records[p.val].challenge = .left .children .bad ∧
      ∀ y, F i y → SpoilerGraph.Cites G.records G.records[p.val] .bad (.leaf y) := by
  have top := root_move nonempty valid j hl hr
  have cv := (valid.1 j.val j.isLt).2.2.1 _ _ top
  obtain ⟨p, cited, hp, pl, pr⟩ := cv.2 (.parent i) (hr ▸ RightStep.top i)
  have child := parent_move nonempty valid ⟨p, hp⟩ i pl pr
  refine ⟨⟨p, hp⟩, cited, pl, pr, child, fun y hy => ?_⟩
  exact (((valid.1 p hp).2.2.1 _ _ child).2 (.leaf y)) (pr ▸ RightStep.children i y hy)

private def leafName : Option (LeftState × RightState I Y) → Option Y
  | some (.bad, .leaf y) => some y
  | _ => none

private def leafKey (y : Y) : LeftState × RightState I Y := (.bad, .leaf y)
private def parentKey (i : I) : Option (LeftState × RightState I Y) := some (.parent, .parent i)

/-- In every exact certificate and every exact contiguous serialization of it,
the projected leaf word realizes the entire indexed set family and there is
one separately charged physical cell per parent. -/
theorem arbitrary_raw_lower [Fintype I] [Nonempty I]
    (rows : I → List Y) (distinct : ∀ i, (rows i).Nodup)
    (nonempty : ∀ i, ∃ y, y ∈ rows i)
    (checked : Quotient.Exact left (right (fun i y => y ∈ rows i)) G)
    (j : Fin G.records.length) (hl : G.records[j.val].left = .root)
    (hr : G.records[j.val].right = .root) (raw : List ℕ)
    (physical : ∀ t : Fin G.records.length, ExactWindow raw G.records[t.val].replies)
    (k : ℕ) (leafLower : ∀ w, (∀ i, ExactWindow w (rows i)) → k ≤ w.length) :
    k + Fintype.card I ≤ raw.length := by
  classical
  let named := raw.map (recordKey G)
  let projected := named.filterMap leafName
  have forced := all_forced nonempty checked.valid j hl hr
  have hlower : k ≤ projected.length := leafLower projected (by
    intro i
    obtain ⟨p, _, pl, pr, move, _⟩ := forced i
    have kinj : Function.Injective (leafKey (I := I) (Y := Y)) := by
      intro x y h
      simpa [leafKey] using h
    have complete : ∀ z : LeftState × RightState I Y, z ∈ (rows i).map leafKey ↔
        Quotient.Responds left (right (fun i y => y ∈ rows i)) G.records[p.val].left
          G.records[p.val].right G.records[p.val].challenge z.1 z.2 := by
      rintro ⟨x, y⟩
      rw [pl, pr, move]
      constructor
      · intro hz
        obtain ⟨y', hy', eq⟩ := List.mem_map.mp hz
        cases eq
        exact ⟨rfl, RightStep.children i y' hy'⟩
      · rintro ⟨rfl, step⟩
        change RightStep _ _ _ _ at step
        cases step with
        | children _ y' hy' => exact List.mem_map.mpr ⟨y', hy', rfl⟩
    have h := reply_key_window checked p (physical p) _ ((distinct i).map kinj) complete
    have h' := filterMap_window h leafName
    simpa [projected, named, List.filterMap_map, Function.comp_def, leafName, leafKey] using h')
  let outside := named.filter (fun z => !(leafName z).isSome)
  have allParents : ∀ i, parentKey (Y := Y) i ∈ outside := by
    intro i
    obtain ⟨p, hp, pl, pr, _, _⟩ := forced i
    have mem := window_subset (physical j) hp
    have here : parentKey (Y := Y) i ∈ named := List.mem_map.mpr
      ⟨p.val, mem, by simp only [recordKey_at p.isLt, pl, pr, parentKey]⟩
    exact List.mem_filter.mpr ⟨here, rfl⟩
  have pinj : Function.Injective (parentKey (I := I) (Y := Y)) := by
    intro x y h
    simpa [parentKey] using h
  let charge : I → {z // z ∈ outside.toFinset} :=
    fun i => ⟨parentKey i, List.mem_toFinset.mpr (allParents i)⟩
  have cinj : Function.Injective charge := fun _ _ h => pinj (congrArg Subtype.val h)
  have hcard : Fintype.card I ≤ outside.toFinset.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective charge cinj
  have hother := hcard.trans (List.toFinset_card_le _)
  have part := List.length_eq_length_filter_add (l := named) (fun z => (leafName z).isSome)
  have len : projected.length = (named.filter (fun z => (leafName z).isSome)).length := by
    simp [projected, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  have total : named.length = raw.length := by simp [named]
  change Fintype.card I ≤ (named.filter fun z => !(leafName z).isSome).length at hother
  omega

end Family

end Issy.Bisimulation.ReplyEmbedding

/-- info: 'Issy.Bisimulation.ReplyEmbedding.decoded_window_infix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.decoded_window_infix

/-- info: 'Issy.Bisimulation.ReplyEmbedding.native_graph_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.native_graph_window

/-- info: 'Issy.Bisimulation.ReplyEmbedding.native_raw_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.native_raw_lower

/-- info: 'Issy.Bisimulation.ReplyEmbedding.no_bisimilar_citation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.no_bisimilar_citation

/-- info: 'Issy.Bisimulation.ReplyEmbedding.no_bisimilar_reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.no_bisimilar_reply

/--
info: 'Issy.Bisimulation.ReplyEmbedding.accepted_no_bisimilar_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.accepted_no_bisimilar_reply

/-- info: 'Issy.Bisimulation.ReplyEmbedding.forced_left_of_backups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.forced_left_of_backups

/-- info: 'Issy.Bisimulation.ReplyEmbedding.accepted_forced_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.accepted_forced_left

/-- info: 'Issy.Bisimulation.ReplyEmbedding.reply_key_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.reply_key_window

/-- info: 'Issy.Bisimulation.ReplyEmbedding.Family.backup_bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.Family.backup_bisimulation

/-- info: 'Issy.Bisimulation.ReplyEmbedding.Family.root_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.Family.root_move

/-- info: 'Issy.Bisimulation.ReplyEmbedding.Family.parent_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.Family.parent_move

/-- info: 'Issy.Bisimulation.ReplyEmbedding.Family.all_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.Family.all_forced

/-- info: 'Issy.Bisimulation.ReplyEmbedding.Family.arbitrary_raw_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.ReplyEmbedding.Family.arbitrary_raw_lower

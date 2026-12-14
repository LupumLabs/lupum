import Issy.Bisimulation.QuotientBounds
import Issy.Bisimulation.NativeAcceptance
import Issy.Bisimulation.ReplyLayout

/-! Transport only a returned, accepted certificate. Native acceptance of the
encoded output recomputes every obligation on the destination tables. -/

namespace Issy.Bisimulation.Wire

open Aeneas Aeneas.Std Result WP MinervaOrder.Spine
open Issy.Bisimulation.Quotient
open Native (Chal Rel Shaped machine WireRecord StrongWire citedAnswer citedDepth key reply)

private theorem pair_injective {G : Graph} {T U : LTS ℕ ℕ} (h : Exact T U G)
    {i j : Fin G.records.length}
    (left : G.records[i.val].left = G.records[j.val].left)
    (right : G.records[i.val].right = G.records[j.val].right) : i = j := by
  have eq :
      (G.records.map fun r => (r.left, r.right))[i.val]'(by simp) =
      (G.records.map fun r => (r.left, r.right))[j.val]'(by simp) := by
    simp only [List.getElem_map, left, right]
  exact Fin.ext (h.keys.getElem_inj_iff.mp eq)

private theorem answer_at {G : Graph} (fits : Fits G) (i j : Fin G.records.length) {k : ℕ}
    (hk : k < G.records[i.val].replies.length) (hj : G.records[i.val].replies[k] = j.val) :
    citedAnswer (challenges fits).val (replyBuffer fits).val (challenge fits i) k =
      challenge fits j := by
  unfold citedAnswer
  rw [cite_eq fits i hk, hj, Native.at'_eq (by simp), get_challenges]

private def defense (left right : List Rel) (c : Chal) (state : ℕ) : Prop :=
  if c.from_left then (machine right).step c.right.val c.label.val state
  else (machine left).step c.left.val c.label.val state

private theorem responds_wire {G : Graph} (fits : Fits G) (left right : List Rel)
    (i j : Fin G.records.length) :
    Responds (machine left) (machine right) G.records[i.val].left G.records[i.val].right
        G.records[i.val].challenge G.records[j.val].left G.records[j.val].right ↔
      key (challenge fits i) (challenge fits j) = (challenge fits i).target ∧
      defense left right (challenge fits i) (reply (challenge fits i) (challenge fits j)).val := by
  obtain ⟨li, ri, ai, si, ti, _, _, _⟩ := challenge_fields fits i
  obtain ⟨lj, rj, _, _, _, _, _, _⟩ := challenge_fields fits j
  cases call : G.records[i.val].challenge <;>
    simp [Responds, key, reply, defense, li, ri, ai, si, ti, lj, rj, call, label, target, fromLeft,
      Native.usize_eq_iff]

private theorem cites_wire {G : Graph} (fits : Fits G) (left right : List Rel)
    (checked : Exact (machine left) (machine right) G) (i : Fin G.records.length) :
    ∀ k (hk : k < G.records[i.val].replies.length), ∃ j : Fin G.records.length,
      G.records[i.val].replies[k] = j.val ∧ j.val < i.val ∧
      key (challenge fits i) (challenge fits j) = (challenge fits i).target ∧
      defense left right (challenge fits i) (reply (challenge fits i) (challenge fits j)).val := by
  intro k hk
  have member := List.getElem_mem hk
  obtain ⟨hj, prior, _⟩ := (checked.valid.1 i.val i.isLt).2.1 _ member
  obtain ⟨_, legal⟩ := checked.legal i.val i.isLt _ member
  exact ⟨⟨_, hj⟩, rfl, prior, (responds_wire fits left right i ⟨_, hj⟩).mp legal⟩

private theorem cited_depth {G : Graph} (fits : Fits G) (left right : List Rel)
    (checked : Exact (machine left) (machine right) G) (i : Fin G.records.length) :
    citedDepth (challenges fits).val (replyBuffer fits).val (challenge fits i)
        G.records[i.val].replies.length =
      (G.records[i.val].replies.map (fun j => ((G.records[j]?).map Record.depth).getD 0)).foldl max 0 := by
  rw [Native.citedDepth_eq_foldl]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hl hr
    have hk : k < G.records[i.val].replies.length := by simpa using hr
    obtain ⟨j, eq, _, _, _⟩ := cites_wire fits left right checked i k hk
    simp only [List.getElem_map, List.getElem_range]
    rw [answer_at fits i j hk eq, eq, List.getElem?_eq_getElem j.isLt]
    exact (challenge_fields fits j).2.2.2.2.2.2.2

private theorem defense_complete {G : Graph} (fits : Fits G) (left right : List Rel)
    (checked : Exact (machine left) (machine right) G) (i : Fin G.records.length) (state : ℕ)
    (step : defense left right (challenge fits i) state) :
    ∃ k, k < (challenge fits i).replies_len.val ∧
      (reply (challenge fits i)
        (citedAnswer (challenges fits).val (replyBuffer fits).val (challenge fits i) k)).val = state := by
  obtain ⟨li, ri, ai, si, ti, _, count, _⟩ := challenge_fields fits i
  let x := if (challenge fits i).from_left then (challenge fits i).target.val else state
  let y := if (challenge fits i).from_left then state else (challenge fits i).target.val
  have response : Responds (machine left) (machine right) G.records[i.val].left G.records[i.val].right
      G.records[i.val].challenge x y := by
    cases call : G.records[i.val].challenge <;>
      simp [x, y, Responds, defense, call, li, ri, ai, si, ti, fromLeft, label, target] at step ⊢ <;>
      exact step
  obtain ⟨j, mem, hj, lx, ry⟩ := (checked.cites_iff i.val i.isLt x y).mpr response
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨k, by rwa [count], ?_⟩
  rw [answer_at fits i ⟨j, hj⟩ hk eq]
  have fields := challenge_fields fits ⟨j, hj⟩
  cases side : (challenge fits i).from_left
  · simpa [reply, side, fields.1, x] using lx
  · simpa [reply, side, fields.2.1, y] using ry

private theorem wire_record {G : Graph} (fits : Fits G) {left right : List Rel}
    (checked : Exact (machine left) (machine right) G) (labels : right.length = left.length)
    (i : Fin G.records.length) {ls rs : ℕ}
    (leftBound : G.records[i.val].left < ls) (rightBound : G.records[i.val].right < rs)
    (targetBound : target G.records[i.val].challenge <
      (if fromLeft G.records[i.val].challenge then ls else rs)) :
    WireRecord left right (challenges fits).val (replyBuffer fits).val ls rs i.val
      (challenge fits i) := by
  obtain ⟨li, ri, ai, si, ti, start, count, depth⟩ := challenge_fields fits i
  have cover := (checked.valid.1 i.val i.isLt).2.2
  have move : if (challenge fits i).from_left then
      (machine left).step (challenge fits i).left.val (challenge fits i).label.val
        (challenge fits i).target.val
    else (machine right).step (challenge fits i).right.val (challenge fits i).label.val
      (challenge fits i).target.val := by
    cases call : G.records[i.val].challenge with
    | left a t => simpa [li, si, ai, ti, call, fromLeft, label, target] using (cover.1 a t call).1
    | right a t => simpa [ri, si, ai, ti, call, fromLeft, label, target] using (cover.2 a t call).1
  have labelBound : (challenge fits i).label.val < left.length := by
    split at move
    · exact move.choose
    · exact labels ▸ move.choose
  refine ⟨li ▸ leftBound, ri ▸ rightBound, labelBound, ?_, move, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ti, si] using targetBound
  · change _ ≤ (replyBuffer fits).length
    rw [start, count, replies_length]
    exact replyEnd_le G.records i.isLt
  · intro k hk
    rw [count] at hk
    obtain ⟨j, eq, prior, _, _⟩ := cites_wire fits left right checked i k hk
    rw [cite_eq fits i hk, eq]
    exact prior
  · intro k hk
    rw [count] at hk
    obtain ⟨j, eq, _, keyEq, _⟩ := cites_wire fits left right checked i k hk
    rwa [answer_at fits i j hk eq]
  · intro k l kl hl repeated
    rw [count] at hl
    have hk := kl.trans hl
    obtain ⟨j, eqj, _, keyj, _⟩ := cites_wire fits left right checked i k hk
    obtain ⟨m, eqm, _, keym, _⟩ := cites_wire fits left right checked i l hl
    rw [answer_at fits i j hk eqj, answer_at fits i m hl eqm] at repeated
    have keyVal := congrArg UScalar.val (keyj.trans keym.symm)
    have replyVal := congrArg UScalar.val repeated
    have jf := challenge_fields fits j
    have mf := challenge_fields fits m
    have same : j = m := by
      cases side : (challenge fits i).from_left
      · exact pair_injective checked (by simpa [reply, side, jf.1, mf.1] using replyVal)
          (by simpa [key, side, jf.2.1, mf.2.1] using keyVal)
      · exact pair_injective checked (by simpa [key, side, jf.1, mf.1] using keyVal)
          (by simpa [reply, side, jf.2.1, mf.2.1] using replyVal)
    exact (Nat.ne_of_lt kl) <|
      (checked.replies i.val i.isLt).getElem_inj_iff.mp (eqj.trans (same ▸ eqm.symm))
  · intro state
    change defense left right (challenge fits i) state ↔ _
    refine ⟨defense_complete fits left right checked i state, ?_⟩
    rintro ⟨k, hk, eq⟩
    rw [count] at hk
    obtain ⟨j, cite, _, _, legal⟩ := cites_wire fits left right checked i k hk
    rw [answer_at fits i j hk cite] at eq
    rwa [← eq]
  · rw [depth, count, cited_depth fits left right checked i]
    exact checked.depth i.val i.isLt

/-- One side of a well-formed bounded labelled table. -/
structure Table (rows : Slice Rel) (states : Usize) : Prop where
  positive : 0 < states.val
  bounded : states.val ≤ 64
  counts : ∀ a (ha : a < rows.length), rows.val[a].states = states
  targets : ∀ p a q, (machine rows.val).step p a q → q < states.val

structure Tables (left right : Slice Rel) (ls rs : Usize) : Prop where
  labels : 0 < left.length
  aligned : right.length = left.length
  left : Table left ls
  right : Table right rs

private theorem Tables.shaped {left right : Slice Rel} {ls rs records root : Usize}
    (tables : Tables left right ls rs) (rootBound : root.val < records.val) :
    Shaped left right records root ls rs where
  left_pos := tables.labels
  right_len := tables.aligned
  root_lt := rootBound
  ls_eq h := (tables.left.counts 0 h).symm
  rs_eq h := (tables.right.counts 0 h).symm
  ls_pos := tables.left.positive
  ls_le := tables.left.bounded
  rs_pos := tables.right.positive
  rs_le := tables.right.bounded
  left_states := tables.left.counts
  right_states := tables.right.counts

private theorem Tables.move_bounds {left right : Slice Rel} {ls rs : Usize} {G : Graph}
    (tables : Tables left right ls rs) (checked : Exact (machine left.val) (machine right.val) G)
    (i : ℕ) (hi : i < G.records.length) :
    label G.records[i].challenge < left.length ∧
      target G.records[i].challenge < (if fromLeft G.records[i].challenge then ls.val else rs.val) := by
  have cover := (checked.valid.1 i hi).2.2
  cases call : G.records[i].challenge with
  | left a t =>
    have move := (cover.1 a t call).1
    exact ⟨move.choose, tables.left.targets _ _ _ move⟩
  | right a t =>
    have move := (cover.2 a t call).1
    exact ⟨tables.aligned ▸ move.choose, tables.right.targets _ _ _ move⟩

private theorem wire_capacity : 64 * 64 * 64 ≤ Usize.max := by scalar_tac

/-- Exact citations fit into the bounded machine format using disjoint windows. -/
def Tables.fits {left right : Slice Rel} {ls rs : Usize} {G : Graph}
    (tables : Tables left right ls rs) (checked : Exact (machine left.val) (machine right.val) G)
    (pairs : PairsInBounds G ls.val rs.val) : Fits G := by
  have leftWidth := tables.left.bounded
  have rightWidth := tables.right.bounded
  have recordLimit : G.records.length ≤ 64 * 64 :=
    (checked.records_length_le pairs).trans (Nat.mul_le_mul leftWidth rightWidth)
  have recordWords : G.records.length ≤ Usize.max := recordLimit.trans (by
    have := wire_capacity
    omega)
  have flatLimit : (flatReplies G.records).length ≤ 64 * 64 * 64 :=
    (checked.flatMap_replies_length_le pairs).trans
      (Nat.mul_le_mul recordLimit (max_le leftWidth rightWidth))
  refine ⟨recordWords, flatLimit.trans wire_capacity, checked.valid.2.le.trans recordWords, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨lb, rb⟩ := pairs i hi
    obtain ⟨a, t⟩ := tables.move_bounds checked i hi
    have targetWidth : target G.records[i].challenge ≤ 64 := by
      split at t
      · exact t.le.trans leftWidth
      · exact t.le.trans rightWidth
    have stateFits : 64 ≤ Usize.max := by
      have := wire_capacity
      omega
    exact ⟨(lb.le.trans leftWidth).trans stateFits, (rb.le.trans rightWidth).trans stateFits,
      a.le.trans (Slice.length_ineq left), targetWidth.trans stateFits,
      (checked.depth_le_index_succ i hi).trans (hi.trans_le recordWords)⟩
  · intro j hj
    obtain ⟨r, hr, cites⟩ := List.mem_flatMap.mp hj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ((checked.valid.1 i hi).2.1 j cites).choose.le.trans recordWords

theorem strongWire {left right : Slice Rel} {ls rs : Usize} {G : Graph}
    (tables : Tables left right ls rs) (checked : Exact (machine left.val) (machine right.val) G)
    (pairs : PairsInBounds G ls.val rs.val) (fits : Fits G) :
    StrongWire left right (challenges fits) (replyBuffer fits) (root fits) ls rs := by
  refine ⟨tables.shaped (by simpa using checked.valid.2), ?_, ?_⟩
  · intro i hi
    rw [get_challenges fits hi]
    have hr : i < G.records.length := by simpa using hi
    exact wire_record fits checked tables.aligned ⟨i, hr⟩ (pairs i hr).1 (pairs i hr).2
      (tables.move_bounds checked i hr).2
  · intro i j hi hj prior same
    have ilt : i < G.records.length := by simpa using hi
    have jlt : j < G.records.length := by simpa using hj
    rw [get_challenges fits hi, get_challenges fits hj] at same
    have fi := challenge_fields fits ⟨i, ilt⟩
    have fj := challenge_fields fits ⟨j, jlt⟩
    have eq : (⟨i, ilt⟩ : Fin G.records.length) = ⟨j, jlt⟩ :=
      pair_injective checked (by simpa only [fi.1, fj.1] using congrArg (fun p => p.1.val) same)
        (by simpa only [fi.2.1, fj.2.1] using congrArg (fun p => p.2.val) same)
    exact (Nat.ne_of_lt prior) (congrArg Fin.val eq)

/-- The checker returns the depth of the encoded root on the destination tables. -/
theorem encoded_accepts {left right : Slice Rel} {ls rs : Usize} {G : Graph}
    (tables : Tables left right ls rs) (checked : Exact (machine left.val) (machine right.val) G)
    (pairs : PairsInBounds G ls.val rs.val) (fits : Fits G) :
    issy.bisimulation.spoiler_check_extraction_root left right (challenges fits) (replyBuffer fits)
        (root fits) = ok (.Apart (challenge fits ⟨G.root, checked.valid.2⟩).depth) := by
  simpa only [get_challenges, root_val] using (strongWire tables checked pairs fits).accepts

private def indexedMachine (rows : Array Rel) : LTS ℕ ℕ :=
  ⟨fun p a q => ∃ h : a < rows.size, (Native.row rows[a] p).val.testBit q = true⟩

private theorem indexedMachine_eq (rows : Array Rel) : indexedMachine rows = machine rows.toList :=
  rfl

local instance stepDecidable (rows : Array Rel) (p a q : ℕ) :
    Decidable ((indexedMachine rows).step p a q) :=
  if ha : a < rows.size then
    decidable_of_iff ((Native.row rows[a] p).val.testBit q = true) (by simp [indexedMachine, ha])
  else isFalse (fun ⟨h, _⟩ => ha h)

/-- Index replies once and keep the denotation's clipping rule. -/
private def indexedGraph (rows : List Chal) (replies : List Usize) (root : Usize) : Graph :=
  let cells := replies.toArray
  ⟨rows.map (fun c => { Native.toRecord [] c with replies :=
    (cells.extract c.replies_start.val (c.replies_start.val + c.replies_len.val)).toList.map (·.val) }),
    root.val⟩

private theorem indexedGraph_eq (rows : List Chal) (replies : List Usize) (root : Usize) :
    indexedGraph rows replies root = Native.toGraph rows replies root := by
  simp [indexedGraph, Native.toGraph, Native.toRecord, Native.window]

abbrev repacking (sourceRows : Slice Chal) (sourceReplies : Slice Usize) (sourceRoot : Usize)
    (left right : Array Rel) (leftMap rightMap : ℕ → ℕ) : Repacking ℕ ℕ ℕ ℕ ℕ :=
  ⟨indexedGraph sourceRows.val sourceReplies.val sourceRoot, leftMap, rightMap,
    indexedMachine left, indexedMachine right⟩

private theorem image_pairs (D : Repacking ℕ ℕ ℕ ℕ ℕ)
    [∀ p a q, Decidable (D.targetLeft.step p a q)]
    [∀ p a q, Decidable (D.targetRight.step p a q)]
    (h : D.source.root < D.source.records.length) {ls rs : ℕ}
    (bounded : ∀ i : D.Index, (D.key i).1 < ls ∧ (D.key i).2 < rs) :
    PairsInBounds (D.pack h) ls rs := by
  intro i hi
  obtain ⟨old, _, eq, _⟩ := D.row_origin i hi
  change D.rows[i].left < ls ∧ D.rows[i].right < rs
  rw [eq, D.row_fields]
  exact bounded old

/-- Repack an actual accepted return using its numeric state keys. The flat
reply buffer is bounded by the old logical citation count. -/
theorem transport_accepted
    (oldLeft oldRight left right : Slice Rel) (sourceRows : Slice Chal)
    (sourceReplies : Slice Usize) (sourceRoot sourceDepth : Usize)
    (leftMap rightMap : ℕ → ℕ) {ls rs : Usize}
    (leftImage : ExactImage (machine oldLeft.val) (machine left.val) leftMap)
    (rightImage : ExactImage (machine oldRight.val) (machine right.val) rightMap)
    (tables : Tables left right ls rs)
    (bounds : ∀ i (hi : i < sourceRows.length),
      leftMap sourceRows.val[i].left.val < ls.val ∧ rightMap sourceRows.val[i].right.val < rs.val)
    (accepted : issy.bisimulation.spoiler_check_extraction_root oldLeft oldRight sourceRows sourceReplies
        sourceRoot = ok (.Apart sourceDepth)) :
    let leftTable := left.val.toArray
    let rightTable := right.val.toArray
    let D := repacking sourceRows sourceReplies sourceRoot leftTable rightTable leftMap rightMap
    ∃ valid : D.source.Valid (machine oldLeft.val) (machine oldRight.val),
      let packed : { G : Graph // G.root < G.records.length } :=
        ⟨D.packCoded (.refl Nat) (.refl Nat) valid.2, by
          simpa only [D.packCoded_eq] using D.pack_root_lt valid.2⟩
      ∃ fits : Fits packed.val,
      let result := challenge fits ⟨packed.val.root, packed.property⟩
      issy.bisimulation.spoiler_check_extraction_root left right (challenges fits) (replyBuffer fits)
          (root fits) = ok (.Apart result.depth) ∧
      (result.left.val, result.right.val) =
        (leftMap (D.source.records[D.source.root]'valid.2).left,
          rightMap (D.source.records[D.source.root]'valid.2).right) ∧
      result.depth.val ≤ sourceDepth.val ∧
      (challenges fits).length ≤ sourceRows.length ∧
      (replyBuffer fits).length ≤ (flatReplies D.source.records).length ∧
      ∀ i (hi : i < (challenges fits).length), ∃ (j : ℕ) (hj : j < sourceRows.length),
        (challenges fits).val[i].depth.val ≤ sourceRows.val[j].depth.val := by
  intro leftTable rightTable D
  have spec := Native.check_parts_spec oldLeft oldRight sourceRows sourceReplies sourceRoot
  unfold issy.bisimulation.spoiler_check_extraction_root at accepted
  rw [accepted, spec_ok] at spec
  obtain ⟨_, oldValid, depth⟩ := spec sourceDepth rfl
  have valid : D.source.Valid (machine oldLeft.val) (machine oldRight.val) := by
    simpa [D, repacking, indexedGraph_eq] using oldValid
  refine ⟨valid, ?_⟩
  have packed_eq :
      (⟨D.packCoded (.refl Nat) (.refl Nat) valid.2, by
          simpa only [D.packCoded_eq] using D.pack_root_lt valid.2⟩ :
        { G : Graph // G.root < G.records.length }) =
      ⟨D.pack valid.2, D.pack_root_lt valid.2⟩ :=
    Subtype.ext (D.packCoded_eq _ _ _)
  rw [packed_eq]
  have left_eq : D.targetLeft = machine left.val := by
    simp [D, leftTable, indexedMachine_eq]
  have right_eq : D.targetRight = machine right.val := by
    simp [D, rightTable, indexedMachine_eq]
  have checked : Exact (machine left.val) (machine right.val) (D.pack valid.2) := by
    have left_indexed : ExactImage (machine oldLeft.val) D.targetLeft D.left := by
      rw [left_eq]
      exact leftImage
    have right_indexed : ExactImage (machine oldRight.val) D.targetRight D.right := by
      rw [right_eq]
      exact rightImage
    rw [← left_eq, ← right_eq]
    exact D.pack_exact valid left_indexed right_indexed
  have images (i : D.Index) : (D.key i).1 < ls.val ∧ (D.key i).2 < rs.val := by
    have hi : i.val < sourceRows.length := by
      simpa [D, repacking, indexedGraph_eq, Native.toGraph] using i.isLt
    simpa [D, repacking, indexedGraph_eq, Repacking.key, Repacking.old, Native.toGraph, Native.toRecord]
      using bounds i.val hi
  have pairs := image_pairs D valid.2 images
  let fits := tables.fits checked pairs
  refine ⟨fits, encoded_accepts tables checked pairs fits, ?_, ?_, ?_, ?_, ?_⟩
  · have fields := challenge_fields fits ⟨_, D.pack_root_lt valid.2⟩
    simpa only [fields.1, fields.2.1] using D.root_key valid.2
  · have newDepth := (challenge_fields fits ⟨_, D.pack_root_lt valid.2⟩).2.2.2.2.2.2.2
    have oldDepth :
        (D.source.records[D.source.root]'valid.2).depth = sourceDepth.val := by
      simp [D, indexedGraph_eq, Native.toGraph, Native.toRecord, depth]
    simpa only [newDepth, oldDepth] using D.root_depth_le valid
  · simpa [D, repacking, indexedGraph_eq, Native.toGraph] using D.record_count_le valid.2
  · simpa only [replies_length, flatReplies, List.length_flatMap] using D.citation_count_le valid.2
  · intro i hi
    have packedIndex : i < (D.pack valid.2).records.length := by
      simpa only [challenges_length] using hi
    obtain ⟨old, _, origin, _⟩ := D.row_origin i packedIndex
    have sourceIndex : old.val < sourceRows.length := by
      simpa [D, repacking, indexedGraph_eq, Native.toGraph] using old.isLt
    refine ⟨old.val, sourceIndex, ?_⟩
    rw [get_challenges fits hi, (challenge_fields fits ⟨i, packedIndex⟩).2.2.2.2.2.2.2]
    change D.rows[i].depth ≤ _
    rw [origin, D.row_fields]
    change D.height old ≤ _
    simpa [Repacking.rank, Repacking.old, D, repacking, indexedGraph_eq, Native.toGraph, Native.toRecord]
      using D.height_le valid old

end Issy.Bisimulation.Wire

/-- info: 'Issy.Bisimulation.Wire.strongWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.strongWire

/-- info: 'Issy.Bisimulation.Wire.encoded_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.encoded_accepts

/-- info: 'Issy.Bisimulation.Wire.transport_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.transport_accepted

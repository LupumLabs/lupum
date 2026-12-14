/- Canonical-map extensionality for frames and whole states (S646, R-188). -/
import Span.Extensionality
import Station.Normalize
import Minerva.Order.FiniteSupportMembership

open Aeneas Aeneas.Std
open MinervaExtract.CanonicalRows

/-!
The faithfulness theorems lifted pointwise: an inhabited
canonical station row is determined by its tagged denotation, a
canonical frame by its tagged dots, and a canonical whole state by
`denoteWhole`; an empty row is denotation-blind to its station tag,
which is exactly why frames and whole states omit empty rows. The
lifts traverse only the ordered entry-list carrier through
membership and the strict station order; nothing depends on
`BTreeMap` tree shape or insertion history. The corollaries:
a canonical whole state refines exactly one canonical frame, with
existence from `canonicalFrame_refines` and uniqueness here, and at
most one canonical whole state refines a given frame. A total
reverse construction from frames to states remains with the
reverse-decoder boundary.
-/

namespace pure

/-! ## Station-row faithfulness -/

/-- An inhabited canonical station row is determined by its tagged
denotation. Inhabitation is load-bearing: an empty row's tagged dots
are empty for every station tag. -/
theorem CanonicalStationRow.eq_of_taggedDots_eq
    {left right : CanonicalStationRow}
    (leftInhabited : left.Inhabited) (rightInhabited : right.Inhabited)
    (taggedEq : left.taggedDots = right.taggedDots) : left = right := by
  obtain ⟨dot, dotMember⟩ := left.dots_nonempty leftInhabited
  have leftTag : (left.station.val, dot) ∈ left.taggedDots :=
    CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, dotMember⟩
  have stationEq : left.station.val = right.station.val := by
    have rightTag : (left.station.val, dot) ∈ right.taggedDots := by
      rw [← taggedEq]
      exact leftTag
    exact (CanonicalStationRow.mem_taggedDots_iff.mp rightTag).1
  have dotsEq : left.row.dots = right.row.dots := by
    ext value
    constructor
    · intro member
      have tagged : (left.station.val, value) ∈ right.taggedDots := by
        rw [← taggedEq]
        exact CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, member⟩
      exact (CanonicalStationRow.mem_taggedDots_iff.mp tagged).2
    · intro member
      have tagged : (right.station.val, value) ∈ left.taggedDots := by
        rw [taggedEq]
        exact CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, member⟩
      exact (CanonicalStationRow.mem_taggedDots_iff.mp tagged).2
  have rowEq : left.row = right.row :=
    Row.eq_of_dots_eq left.canonical right.canonical dotsEq
  have stationEq' : left.station = right.station :=
    UScalar.eq_of_val_eq stationEq
  rcases left with ⟨leftStation, leftRow, leftCanonical⟩
  rcases right with ⟨rightStation, rightRow, rightCanonical⟩
  simp only at stationEq' rowEq
  subst stationEq'
  subst rowEq
  rfl

/-! ## Canonical-frame extensionality -/

private def rowsTagged : List CanonicalStationRow → Finset (Nat × Nat)
  | [] => ∅
  | row :: rows => row.taggedDots ∪ rowsTagged rows

private theorem mem_rowsTagged {rows : List CanonicalStationRow}
    {taggedDot : Nat × Nat} :
    taggedDot ∈ rowsTagged rows ↔
      ∃ row ∈ rows, taggedDot ∈ row.taggedDots := by
  induction rows with
  | nil => simp [rowsTagged]
  | cons row rows ih => simp [rowsTagged, ih]

private theorem taggedDots_eq_rowsTagged (frame : CanonicalFrame) :
    frame.taggedDots = rowsTagged frame.rows := by
  ext ⟨station, dot⟩
  rw [CanonicalFrame.mem_taggedDots_iff, mem_rowsTagged]
  simp only [CanonicalStationRow.mem_taggedDots_iff]

private theorem station_le_of_mem_rowsTagged
    {row : CanonicalStationRow} {rows : List CanonicalStationRow}
    (ordered : (row :: rows).IsChain StationSeparated)
    {station dot : Nat}
    (member : (station, dot) ∈ rowsTagged (row :: rows)) :
    row.station.val ≤ station := by
  rw [mem_rowsTagged] at member
  obtain ⟨other, otherMember, tagMember⟩ := member
  have stationEq := (CanonicalStationRow.mem_taggedDots_iff.mp tagMember).1
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · omega
  · have separated :=
      (List.pairwise_cons.mp ordered.pairwise).1 other tailMember
    unfold StationSeparated at separated
    omega

private theorem head_tagged_disjoint
    {row : CanonicalStationRow} {rows : List CanonicalStationRow}
    (ordered : (row :: rows).IsChain StationSeparated) :
    Disjoint row.taggedDots (rowsTagged rows) := by
  rw [Finset.disjoint_left]
  rintro ⟨station, dot⟩ headMember tailMember
  rw [CanonicalStationRow.mem_taggedDots_iff] at headMember
  rw [mem_rowsTagged] at tailMember
  obtain ⟨other, otherMember, tagMember⟩ := tailMember
  rw [CanonicalStationRow.mem_taggedDots_iff] at tagMember
  have separated :=
    (List.pairwise_cons.mp ordered.pairwise).1 other otherMember
  unfold StationSeparated at separated
  omega

private theorem head_tagged_subset
    {left right : CanonicalStationRow}
    {leftTail rightTail : List CanonicalStationRow}
    (rightChain : (right :: rightTail).IsChain StationSeparated)
    (stationEq : left.station.val = right.station.val)
    (taggedEq : rowsTagged (left :: leftTail) =
      rowsTagged (right :: rightTail)) :
    left.taggedDots ⊆ right.taggedDots := by
  rintro ⟨station, dot⟩ member
  have stationIs := (CanonicalStationRow.mem_taggedDots_iff.mp member).1
  have inRight : (station, dot) ∈ rowsTagged (right :: rightTail) := by
    rw [← taggedEq]
    exact mem_rowsTagged.mpr ⟨left, by simp, member⟩
  rw [mem_rowsTagged] at inRight
  obtain ⟨other, otherMember, tagMember⟩ := inRight
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · exact tagMember
  · have otherIs := (CanonicalStationRow.mem_taggedDots_iff.mp tagMember).1
    have separated :=
      (List.pairwise_cons.mp rightChain.pairwise).1 other tailMember
    unfold StationSeparated at separated
    omega

private theorem rows_eq_of_rowsTagged_eq :
    ∀ {lefts rights : List CanonicalStationRow},
      lefts.IsChain StationSeparated → rights.IsChain StationSeparated →
      (∀ row ∈ lefts, row.Inhabited) → (∀ row ∈ rights, row.Inhabited) →
      rowsTagged lefts = rowsTagged rights → lefts = rights := by
  intro lefts
  induction lefts with
  | nil =>
      intro rights _ _ _ rightsInhabited taggedEq
      cases rights with
      | nil => rfl
      | cons right rightTail =>
          obtain ⟨dot, dotMember⟩ :=
            right.dots_nonempty (rightsInhabited right (by simp))
          have member : (right.station.val, dot) ∈
              rowsTagged (right :: rightTail) :=
            mem_rowsTagged.mpr ⟨right, by simp,
              CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, dotMember⟩⟩
          rw [← taggedEq] at member
          simp [rowsTagged] at member
  | cons left leftTail ih =>
      intro rights leftChain rightChain leftsInhabited rightsInhabited
        taggedEq
      cases rights with
      | nil =>
          obtain ⟨dot, dotMember⟩ :=
            left.dots_nonempty (leftsInhabited left (by simp))
          have member : (left.station.val, dot) ∈
              rowsTagged (left :: leftTail) :=
            mem_rowsTagged.mpr ⟨left, by simp,
              CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, dotMember⟩⟩
          rw [taggedEq] at member
          simp [rowsTagged] at member
      | cons right rightTail =>
          have stationEq : left.station.val = right.station.val := by
            obtain ⟨leftDot, leftDotMember⟩ :=
              left.dots_nonempty (leftsInhabited left (by simp))
            obtain ⟨rightDot, rightDotMember⟩ :=
              right.dots_nonempty (rightsInhabited right (by simp))
            have leftLow : right.station.val ≤ left.station.val := by
              refine station_le_of_mem_rowsTagged rightChain (dot := leftDot) ?_
              rw [← taggedEq]
              exact mem_rowsTagged.mpr ⟨left, by simp,
                CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, leftDotMember⟩⟩
            have rightLow : left.station.val ≤ right.station.val := by
              refine station_le_of_mem_rowsTagged leftChain (dot := rightDot) ?_
              rw [taggedEq]
              exact mem_rowsTagged.mpr ⟨right, by simp,
                CanonicalStationRow.mem_taggedDots_iff.mpr ⟨rfl, rightDotMember⟩⟩
            omega
          have headTaggedEq : left.taggedDots = right.taggedDots :=
            Finset.Subset.antisymm
              (head_tagged_subset rightChain stationEq taggedEq)
              (head_tagged_subset leftChain stationEq.symm taggedEq.symm)
          have headEq : left = right :=
            CanonicalStationRow.eq_of_taggedDots_eq
              (leftsInhabited left (by simp))
              (rightsInhabited right (by simp)) headTaggedEq
          subst headEq
          have tailTaggedEq : rowsTagged leftTail = rowsTagged rightTail := by
            have leftSplit : rowsTagged leftTail =
                rowsTagged (left :: leftTail) \ left.taggedDots := by
              rw [rowsTagged, Finset.union_sdiff_cancel_left
                (head_tagged_disjoint leftChain)]
            have rightSplit : rowsTagged rightTail =
                rowsTagged (left :: rightTail) \ left.taggedDots := by
              rw [rowsTagged, Finset.union_sdiff_cancel_left
                (head_tagged_disjoint rightChain)]
            rw [leftSplit, rightSplit, taggedEq]
          have tailsEq : leftTail = rightTail :=
            ih (rights := rightTail) leftChain.tail rightChain.tail
              (fun row member => leftsInhabited row (by simp [member]))
              (fun row member => rightsInhabited row (by simp [member]))
              tailTaggedEq
          rw [tailsEq]

/-- Canonical-map extensionality at the frame level: the tagged
denotation determines the canonical frame, so denotational order on
canonical frames is a partial order and the semantic embedding below
is injective. -/
theorem CanonicalFrame.eq_of_taggedDots_eq {left right : CanonicalFrame}
    (taggedEq : left.taggedDots = right.taggedDots) : left = right := by
  have rowsEq : left.rows = right.rows := by
    refine rows_eq_of_rowsTagged_eq left.ordered right.ordered
      left.inhabited right.inhabited ?_
    rw [← taggedDots_eq_rowsTagged, ← taggedDots_eq_rowsTagged, taggedEq]
  rcases left with ⟨leftRows, leftInhabited, leftOrdered⟩
  rcases right with ⟨rightRows, rightInhabited, rightOrdered⟩
  simp only at rowsEq
  subst rowsEq
  rfl

/-- The semantic embedding is injective on canonical frames. -/
theorem CanonicalFrame.eq_of_ofFrame_eq {left right : CanonicalFrame}
    (supportEq : FrameSupport.ofFrame left = FrameSupport.ofFrame right) :
    left = right :=
  CanonicalFrame.eq_of_taggedDots_eq
    (by simpa using congrArg FrameSupport.dots supportEq)

end pure

namespace Station

open Minerva.Order.FiniteSupportConstructors

/-! ## Generated-state faithfulness -/

private theorem prefix_subset_denote (station : State) :
    Finset.Icc 1 station.floor.val ⊆ denote station :=
  Finset.subset_union_left

private theorem floor_succ_not_mem_denote {station : State}
    (canonical : Canonical station) :
    station.floor.val + 1 ∉ denote station := by
  intro member
  rw [denote, mem_unionNat] at member
  rcases member with prefixMember | exceptionMember
  · rw [mem_interval] at prefixMember
    omega
  · rw [exceptionDots, mem_ofNatList, List.mem_map] at exceptionMember
    obtain ⟨counter, counterMember, counterVal⟩ := exceptionMember
    have := canonical.1 counter counterMember
    omega

/-- The canonical floor is determined by the denotation. -/
theorem floor_eq_of_denote_eq {left right : State}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (denoteEq : denote left = denote right) :
    left.floor.val = right.floor.val := by
  rcases Nat.lt_trichotomy left.floor.val right.floor.val with
    less | equal | more
  · refine absurd ?_ (floor_succ_not_mem_denote leftCanonical)
    rw [denoteEq]
    exact prefix_subset_denote right (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact equal
  · refine absurd ?_ (floor_succ_not_mem_denote rightCanonical)
    rw [← denoteEq]
    exact prefix_subset_denote left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem exceptionDots_cons (entry : Counter) (rest : List Counter) :
    exceptionDots (entry :: rest) = insert entry.val (exceptionDots rest) := by
  apply Finset.ext
  intro value
  simp only [exceptionDots, List.map_cons, mem_ofNatList, Finset.mem_insert,
    List.mem_cons]

private theorem entry_val_le_of_mem_exceptionDots
    {entry : Counter} {rest : List Counter}
    (ordered : Ordered (entry :: rest)) {dot : ℕ}
    (member : dot ∈ exceptionDots (entry :: rest)) : entry.val ≤ dot := by
  rw [exceptionDots_cons, Finset.mem_insert] at member
  rcases member with rfl | tailMember
  · exact Nat.le_refl _
  · rw [exceptionDots, mem_ofNatList, List.mem_map] at tailMember
    obtain ⟨other, otherMember, rfl⟩ := tailMember
    exact Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 other otherMember)

private theorem entry_val_mem_exceptionDots
    (entry : Counter) (rest : List Counter) :
    entry.val ∈ exceptionDots (entry :: rest) := by
  rw [exceptionDots_cons]
  exact Finset.mem_insert_self _ _

/-- Two ascending executable set carriers with one exceptional
denotation hold the same entries. -/
theorem ordered_entries_eq_of_exceptionDots_eq :
    ∀ {lefts rights : List Counter}, Ordered lefts → Ordered rights →
      exceptionDots lefts = exceptionDots rights → lefts = rights := by
  intro lefts
  induction lefts with
  | nil =>
      intro rights _ _ dotsEq
      cases rights with
      | nil => rfl
      | cons right rightTail =>
          have member := entry_val_mem_exceptionDots right rightTail
          rw [← dotsEq] at member
          simp [exceptionDots, ofNatList_nil] at member
  | cons left leftTail ih =>
      intro rights leftOrdered rightOrdered dotsEq
      cases rights with
      | nil =>
          have member := entry_val_mem_exceptionDots left leftTail
          rw [dotsEq] at member
          simp [exceptionDots, ofNatList_nil] at member
      | cons right rightTail =>
          have valEq : left.val = right.val :=
            Nat.le_antisymm
              (entry_val_le_of_mem_exceptionDots leftOrdered
                (dotsEq ▸ entry_val_mem_exceptionDots right rightTail))
              (entry_val_le_of_mem_exceptionDots rightOrdered
                (dotsEq.symm ▸ entry_val_mem_exceptionDots left leftTail))
          have headEq : left = right := UScalar.eq_of_val_eq valEq
          subst headEq
          have leftAbsent : left.val ∉ exceptionDots leftTail := by
            rw [exceptionDots, mem_ofNatList, List.mem_map]
            rintro ⟨other, otherMember, otherVal⟩
            have := (List.pairwise_cons.mp leftOrdered).1 other otherMember
            omega
          have rightAbsent : left.val ∉ exceptionDots rightTail := by
            rw [exceptionDots, mem_ofNatList, List.mem_map]
            rintro ⟨other, otherMember, otherVal⟩
            have := (List.pairwise_cons.mp rightOrdered).1 other otherMember
            omega
          have tailDotsEq :
              exceptionDots leftTail = exceptionDots rightTail := by
            have leftSplit : exceptionDots leftTail =
                (exceptionDots (left :: leftTail)).erase left.val := by
              rw [exceptionDots_cons, Finset.erase_insert leftAbsent]
            have rightSplit : exceptionDots rightTail =
                (exceptionDots (left :: rightTail)).erase left.val := by
              rw [exceptionDots_cons, Finset.erase_insert rightAbsent]
            rw [leftSplit, rightSplit, dotsEq]
          rw [ih (rights := rightTail) (List.Pairwise.of_cons leftOrdered)
            (List.Pairwise.of_cons rightOrdered) tailDotsEq]

private theorem exceptionDots_eq_sdiff_denote {station : State}
    (canonical : Canonical station) :
    exceptionDots station.above.entries =
      denote station \ Finset.Icc 1 station.floor.val := by
  ext dot
  simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le, denote,
    mem_unionNat, mem_interval]
  constructor
  · intro member
    have above : station.floor.val + 1 < dot := by
      rw [exceptionDots, mem_ofNatList, List.mem_map] at member
      obtain ⟨counter, counterMember, rfl⟩ := member
      exact canonical.1 counter counterMember
    exact ⟨Or.inr member, fun _ => by omega⟩
  · rintro ⟨prefixOr | exceptionMember, beyond⟩
    · exact absurd (beyond prefixOr.1) (by omega)
    · exact exceptionMember

/-- Generated-state faithfulness: a canonical `StationDots` value is
determined by its finite denotation. -/
theorem eq_of_denote_eq {left right : State}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (denoteEq : denote left = denote right) : left = right := by
  have floorEq := floor_eq_of_denote_eq leftCanonical rightCanonical denoteEq
  have entriesEq : left.above.entries = right.above.entries := by
    refine ordered_entries_eq_of_exceptionDots_eq leftCanonical.2
      rightCanonical.2 ?_
    rw [exceptionDots_eq_sdiff_denote leftCanonical,
      exceptionDots_eq_sdiff_denote rightCanonical, denoteEq, floorEq]
  have floorEq' : left.floor = right.floor := UScalar.eq_of_val_eq floorEq
  rcases left with ⟨leftFloor, ⟨leftEntries⟩⟩
  rcases right with ⟨rightFloor, ⟨rightEntries⟩⟩
  simp only at floorEq' entriesEq
  subst floorEq'
  subst entriesEq
  rfl

/-! ## Whole-map extensionality -/

private theorem mem_taggedRow {station : Std.U32} {row : State}
    {stationVal dot : ℕ} :
    (stationVal, dot) ∈ (taggedRow station row).dots ↔
      stationVal = station.val ∧ dot ∈ denote row := by
  simp only [taggedRow, mem_tag]
  constructor
  · rintro ⟨source, sourceMember, equality⟩
    have stationEq := congrArg Prod.fst equality
    have dotEq := congrArg Prod.snd equality
    simp only at stationEq dotEq
    rw [dotEq] at sourceMember
    exact ⟨stationEq.symm, sourceMember⟩
  · rintro ⟨stationEq, dotMember⟩
    exact ⟨dot, dotMember, by simp [stationEq]⟩

private theorem mem_denoteRows {entries : List (Std.U32 × State)}
    {stationVal dot : ℕ} :
    (stationVal, dot) ∈ (denoteRows entries).dots ↔
      ∃ entry ∈ entries, stationVal = entry.1.val ∧ dot ∈ denote entry.2 := by
  induction entries with
  | nil => simp [denoteRows, pure.FrameSupport.empty]
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      simp only [denoteRows, mem_unionPair,
        mem_taggedRow, ih, List.mem_cons]
      constructor
      · rintro (⟨stationEq, dotMember⟩ | ⟨other, otherMember, facts⟩)
        · exact ⟨(station, row), Or.inl rfl, stationEq, dotMember⟩
        · exact ⟨other, Or.inr otherMember, facts⟩
      · rintro ⟨other, rfl | otherMember, facts⟩
        · exact Or.inl facts
        · exact Or.inr ⟨other, otherMember, facts⟩

private theorem rowsOrdered_cons {entry : Std.U32 × State}
    {rest : List (Std.U32 × State)} (ordered : RowsOrdered (entry :: rest)) :
    (∀ other ∈ rest, entry.1.val < other.1.val) ∧ RowsOrdered rest := by
  rw [RowsOrdered, List.map_cons, List.pairwise_cons] at ordered
  exact ⟨fun other otherMember =>
    ordered.1 other.1.val (List.mem_map_of_mem otherMember), ordered.2⟩

private theorem station_le_of_mem_denoteRows
    {entry : Std.U32 × State} {rest : List (Std.U32 × State)}
    (ordered : RowsOrdered (entry :: rest)) {stationVal dot : ℕ}
    (member : (stationVal, dot) ∈ (denoteRows (entry :: rest)).dots) :
    entry.1.val ≤ stationVal := by
  rw [mem_denoteRows] at member
  obtain ⟨other, otherMember, stationEq, _⟩ := member
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · omega
  · have := (rowsOrdered_cons ordered).1 other tailMember
    omega

private theorem head_denote_subset
    {left right : Std.U32 × State}
    {leftTail rightTail : List (Std.U32 × State)}
    (rightOrdered : RowsOrdered (right :: rightTail))
    (stationEq : left.1.val = right.1.val)
    (dotsEq : (denoteRows (left :: leftTail)).dots =
      (denoteRows (right :: rightTail)).dots) :
    (taggedRow left.1 left.2).dots ⊆ (taggedRow right.1 right.2).dots := by
  rintro ⟨stationVal, dot⟩ member
  rw [mem_taggedRow] at member
  have inRight : (stationVal, dot) ∈
      (denoteRows (right :: rightTail)).dots := by
    rw [← dotsEq, mem_denoteRows]
    exact ⟨left, by simp, member.1, member.2⟩
  rw [mem_denoteRows] at inRight
  obtain ⟨other, otherMember, otherIs, dotMember⟩ := inRight
  rw [List.mem_cons] at otherMember
  rcases otherMember with rfl | tailMember
  · exact mem_taggedRow.mpr ⟨otherIs, dotMember⟩
  · have stationIs := member.1
    have := (rowsOrdered_cons rightOrdered).1 other tailMember
    omega

private theorem head_denote_disjoint
    {entry : Std.U32 × State} {rest : List (Std.U32 × State)}
    (ordered : RowsOrdered (entry :: rest)) :
    Disjoint (taggedRow entry.1 entry.2).dots (denoteRows rest).dots := by
  rw [Finset.disjoint_left]
  rintro ⟨stationVal, dot⟩ headMember tailMember
  rw [mem_taggedRow] at headMember
  rw [mem_denoteRows] at tailMember
  obtain ⟨other, otherMember, stationEq, _⟩ := tailMember
  have := (rowsOrdered_cons ordered).1 other otherMember
  omega

private theorem entries_eq_of_denoteRows_eq :
    ∀ {lefts rights : List (Std.U32 × State)},
      RowsOrdered lefts → RowsOrdered rights →
      (∀ entry ∈ lefts, Canonical entry.2 ∧ (denote entry.2).Nonempty) →
      (∀ entry ∈ rights, Canonical entry.2 ∧ (denote entry.2).Nonempty) →
      (denoteRows lefts).dots = (denoteRows rights).dots →
      lefts = rights := by
  intro lefts
  induction lefts with
  | nil =>
      intro rights _ _ _ rightsCanonical dotsEq
      cases rights with
      | nil => rfl
      | cons right rightTail =>
          obtain ⟨dot, dotMember⟩ := (rightsCanonical right (by simp)).2
          have member : (right.1.val, dot) ∈
              (denoteRows (right :: rightTail)).dots :=
            mem_denoteRows.mpr ⟨right, by simp, rfl, dotMember⟩
          rw [← dotsEq] at member
          simp [denoteRows, pure.FrameSupport.empty] at member
  | cons left leftTail ih =>
      intro rights leftOrdered rightOrdered leftsCanonical rightsCanonical
        dotsEq
      cases rights with
      | nil =>
          obtain ⟨dot, dotMember⟩ := (leftsCanonical left (by simp)).2
          have member : (left.1.val, dot) ∈
              (denoteRows (left :: leftTail)).dots :=
            mem_denoteRows.mpr ⟨left, by simp, rfl, dotMember⟩
          rw [dotsEq] at member
          simp [denoteRows, pure.FrameSupport.empty] at member
      | cons right rightTail =>
          have stationValEq : left.1.val = right.1.val := by
            obtain ⟨leftDot, leftDotMember⟩ := (leftsCanonical left (by simp)).2
            obtain ⟨rightDot, rightDotMember⟩ :=
              (rightsCanonical right (by simp)).2
            have leftLow : right.1.val ≤ left.1.val := by
              refine station_le_of_mem_denoteRows rightOrdered (dot := leftDot) ?_
              rw [← dotsEq, mem_denoteRows]
              exact ⟨left, by simp, rfl, leftDotMember⟩
            have rightLow : left.1.val ≤ right.1.val := by
              refine station_le_of_mem_denoteRows leftOrdered (dot := rightDot) ?_
              rw [dotsEq, mem_denoteRows]
              exact ⟨right, by simp, rfl, rightDotMember⟩
            omega
          have headTaggedEq : (taggedRow left.1 left.2).dots =
              (taggedRow right.1 right.2).dots :=
            Finset.Subset.antisymm
              (head_denote_subset rightOrdered stationValEq dotsEq)
              (head_denote_subset leftOrdered stationValEq.symm dotsEq.symm)
          have denoteEq : denote left.2 = denote right.2 := by
            ext dot
            constructor
            · intro member
              have tagged : (left.1.val, dot) ∈
                  (taggedRow right.1 right.2).dots := by
                rw [← headTaggedEq]
                exact mem_taggedRow.mpr ⟨rfl, member⟩
              exact (mem_taggedRow.mp tagged).2
            · intro member
              have tagged : (right.1.val, dot) ∈
                  (taggedRow left.1 left.2).dots := by
                rw [headTaggedEq]
                exact mem_taggedRow.mpr ⟨rfl, member⟩
              exact (mem_taggedRow.mp tagged).2
          have stateEq : left.2 = right.2 :=
            eq_of_denote_eq (leftsCanonical left (by simp)).1
              (rightsCanonical right (by simp)).1 denoteEq
          have headEq : left = right := by
            rcases left with ⟨leftStation, leftState⟩
            rcases right with ⟨rightStation, rightState⟩
            simp only at stationValEq stateEq
            rw [UScalar.eq_of_val_eq stationValEq, stateEq]
          subst headEq
          have tailDotsEq : (denoteRows leftTail).dots =
              (denoteRows rightTail).dots := by
            have leftSplit : (denoteRows leftTail).dots =
                (denoteRows (left :: leftTail)).dots \
                  (taggedRow left.1 left.2).dots := by
              show (denoteRows leftTail).dots =
                (pure.FrameSupport.merge (taggedRow left.1 left.2)
                  (denoteRows leftTail)).dots \ (taggedRow left.1 left.2).dots
              rw [pure.FrameSupport.merge_dots,
                Finset.union_sdiff_cancel_left
                  (head_denote_disjoint leftOrdered)]
            have rightSplit : (denoteRows rightTail).dots =
                (denoteRows (left :: rightTail)).dots \
                  (taggedRow left.1 left.2).dots := by
              show (denoteRows rightTail).dots =
                (pure.FrameSupport.merge (taggedRow left.1 left.2)
                  (denoteRows rightTail)).dots \ (taggedRow left.1 left.2).dots
              rw [pure.FrameSupport.merge_dots,
                Finset.union_sdiff_cancel_left
                  (head_denote_disjoint rightOrdered)]
            rw [leftSplit, rightSplit, dotsEq]
          have tailsEq : leftTail = rightTail :=
            ih (rights := rightTail) (rowsOrdered_cons leftOrdered).2
              (rowsOrdered_cons rightOrdered).2
              (fun entry member => leftsCanonical entry (by simp [member]))
              (fun entry member => rightsCanonical entry (by simp [member]))
              tailDotsEq
          rw [tailsEq]

/-- Canonical-map extensionality: a canonical whole state is
determined by its station-tagged denotation. The proof inducts over
the ordered entry list; no `BTreeMap` tree shape or insertion
history enters. -/
theorem whole_eq_of_denote_eq {left right : WholeState}
    (leftCanonical : WholeCanonical left)
    (rightCanonical : WholeCanonical right)
    (denoteEq : denoteWhole left = denoteWhole right) : left = right := by
  have entriesEq : left.stations.entries = right.stations.entries :=
    entries_eq_of_denoteRows_eq leftCanonical.1 rightCanonical.1
      leftCanonical.2 rightCanonical.2
      (congrArg pure.FrameSupport.dots denoteEq)
  rcases left with ⟨⟨leftEntries⟩⟩
  rcases right with ⟨⟨rightEntries⟩⟩
  simp only at entriesEq
  subst entriesEq
  rfl

/-! ## The unique canonical representative -/

/-- One whole state represents at most one canonical frame. -/
theorem representsFrame_unique {dots : WholeState}
    {left right : pure.CanonicalFrame}
    (leftRepresents : RepresentsFrame dots left)
    (rightRepresents : RepresentsFrame dots right) : left = right :=
  pure.CanonicalFrame.eq_of_ofFrame_eq
    (leftRepresents.symm.trans rightRepresents)

/-- One whole state refines exactly one canonical frame. -/
theorem refinesFrame_unique {dots : WholeState}
    {left right : pure.CanonicalFrame}
    (leftRefines : RefinesFrame dots left)
    (rightRefines : RefinesFrame dots right) : left = right :=
  representsFrame_unique leftRefines.2 rightRefines.2

/-- Every refined frame is the constructed canonical frame. -/
theorem refinesFrame_eq_canonicalFrame {dots : WholeState}
    {frame : pure.CanonicalFrame} (refines : RefinesFrame dots frame) :
    frame = canonicalFrame dots refines.1 :=
  representsFrame_unique refines.2 (canonicalFrame_represents dots refines.1)

/-- At most one canonical whole state refines a given frame: with
`refinesFrame_unique` and `canonicalFrame_refines`, canonical states
embed injectively into canonical frames. Existence of a refining
state for every canonical frame is not claimed here; it remains with
the reverse-decoder boundary. -/
theorem refinesFrame_inj {left right : WholeState}
    {frame : pure.CanonicalFrame}
    (leftRefines : RefinesFrame left frame)
    (rightRefines : RefinesFrame right frame) : left = right :=
  whole_eq_of_denote_eq leftRefines.1 rightRefines.1
    (leftRefines.2.trans rightRefines.2.symm)

end Station

/-! Extensionality is theorem-only and adds no project axioms. -/

/-- info: 'pure.CanonicalStationRow.eq_of_taggedDots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalStationRow.eq_of_taggedDots_eq

/-- info: 'pure.CanonicalFrame.eq_of_taggedDots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.eq_of_taggedDots_eq

/-- info: 'pure.CanonicalFrame.eq_of_ofFrame_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.eq_of_ofFrame_eq

/-- info: 'Station.floor_eq_of_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.floor_eq_of_denote_eq

/-- info: 'Station.ordered_entries_eq_of_exceptionDots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.ordered_entries_eq_of_exceptionDots_eq

/-- info: 'Station.eq_of_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.eq_of_denote_eq

/-- info: 'Station.whole_eq_of_denote_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.whole_eq_of_denote_eq

/-- info: 'Station.representsFrame_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.representsFrame_unique

/-- info: 'Station.refinesFrame_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.refinesFrame_unique

/-- info: 'Station.refinesFrame_eq_canonicalFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.refinesFrame_eq_canonicalFrame

/-- info: 'Station.refinesFrame_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.refinesFrame_inj

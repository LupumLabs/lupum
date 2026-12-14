/- Exact frozen-map images, including checked affine arithmetic. -/
import EpochBasis.Funs
import VersionVector.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.Refound

abbrev Dot := metis.dot.Dot
abbrev Map := metis.rhapsody.refound.RefoundMap

def compareDot (left right : Dot) : Ordering :=
  match compare left.station.val right.station.val with
  | .eq =>
      if left.counter.val.val < right.counter.val.val then .lt
      else if left.counter.val.val = right.counter.val.val then .eq else .gt
  | other => other

def lookupDot (query : Dot) : List (Dot × V) → Option V
  | [] => none
  | (key, value) :: rest =>
      match compareDot query key with
      | .lt => none
      | .eq => some value
      | .gt => lookupDot query rest

def ceiling (map : Map) (dot : Dot) : Std.U64 :=
  VersionVector.getValue dot.station map.ceilings.counters.entries

def live (map : Map) (dot : Dot) : Std.U64 :=
  VersionVector.getValue dot.station map.live.entries

theorem cmp_exact (left right : Dot) :
    metis.dot.Dot.Insts.CoreCmpOrd.cmp left right = ok (compareDot left right) := by
  simp [metis.dot.Dot.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU32.cmp,
    core.num.nonzero.NonZero.Insts.CoreCmpOrd.cmp, compareDot]
  cases compare left.station.val right.station.val <;> rfl

theorem lookup_exact (query : Dot) (entries : List (Dot × V)) :
    VersionVector.CollectionModel.lookup (core.borrow.Borrow.Blanket Dot)
        metis.dot.Dot.Insts.CoreCmpOrd query entries = ok (lookupDot query entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      simp only [VersionVector.CollectionModel.lookup, core.borrow.Borrow.Blanket,
        core.borrow.Borrow.Blanket.borrow, bind_tc_ok]
      change (do
        let ordering ← metis.dot.Dot.Insts.CoreCmpOrd.cmp query key
        match ordering with
        | .lt => ok none
        | .eq => ok (some value)
        | .gt =>
          VersionVector.CollectionModel.lookup (core.borrow.Borrow.Blanket Dot)
            metis.dot.Dot.Insts.CoreCmpOrd query rest) = _
      rw [cmp_exact]
      cases ordering : compareDot query key <;> simp_all [lookupDot]

def seekDot (query : Dot) : List (Dot × V) → List (Dot × V) × Option V × List (Dot × V)
  | [] => ([], none, [])
  | pair@(key, value) :: rest =>
      match compareDot query key with
      | .lt => ([], none, pair :: rest)
      | .eq => ([], some value, rest)
      | .gt =>
          let (before, found, after) := seekDot query rest
          (pair :: before, found, after)

def insertDot (query : Dot) (value : V) (entries : List (Dot × V)) : List (Dot × V) :=
  let (before, _, after) := seekDot query entries
  before ++ (query, value) :: after

private theorem compareDot_eq {left right : Dot} (same : compareDot left right = .eq) :
    left = right := by
  have station : left.station.val = right.station.val := by
    unfold compareDot at same
    split at same <;> simp_all
  have counter : left.counter.val.val = right.counter.val.val := by
    have order := Nat.compare_eq_eq.mpr station
    simp only [compareDot, order] at same
    split at same
    · simp at same
    · split at same
      · assumption
      · simp at same
  have stations := UScalar.eq_of_val_eq station
  have counters : left.counter = right.counter := Subtype.ext (UScalar.eq_of_val_eq counter)
  cases left
  cases right
  simp_all

/-- A successful ordered lookup names an actual pair, even without a canonical-list premise. -/
theorem lookupDot_mem {query : Dot} {image : V} {entries : List (Dot × V)}
    (found : lookupDot query entries = some image) : (query, image) ∈ entries := by
  induction entries with
  | nil => simp [lookupDot] at found
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      simp only [lookupDot] at found
      cases order : compareDot query key <;> simp only [order] at found
      · simp at found
      · have same := compareDot_eq order
        simp only [Option.some.injEq] at found
        simp [same, found]
      · exact List.mem_cons_of_mem _ (ih found)

private theorem seekDot_members (query : Dot) (entries : List (Dot × V)) :
    ∀ pair ∈ (seekDot query entries).1 ++ (seekDot query entries).2.2, pair ∈ entries := by
  induction entries with
  | nil => simp [seekDot]
  | cons head rest ih =>
      rcases head with ⟨key, value⟩
      simp only [seekDot]
      cases compareDot query key
      · simp
      · simp only [List.nil_append]
        exact fun _ member => List.mem_cons_of_mem _ member
      · dsimp only
        intro pair member
        simp only [List.cons_append, List.mem_cons] at member ⊢
        exact member.elim Or.inl (fun present => Or.inr (ih pair present))

/-- Insertion can add only its supplied pair; any other retained pair came from the input. -/
theorem insertDot_mem {query : Dot} {value : V} {entries : List (Dot × V)}
    {pair : Dot × V} (member : pair ∈ insertDot query value entries) :
    pair = (query, value) ∨ pair ∈ entries := by
  simp only [insertDot, List.mem_append, List.mem_cons] at member
  rcases member with before | same | after
  · exact Or.inr (seekDot_members query entries pair (List.mem_append_left _ before))
  · exact Or.inl same
  · exact Or.inr (seekDot_members query entries pair (List.mem_append_right _ after))

/-- Equal compacted images must name the same source identity. -/
def UniqueImages (entries : List (Dot × Dot)) : Prop :=
  ∀ left image, (left, image) ∈ entries →
    ∀ right, (right, image) ∈ entries → left = right

def Before (left right : Dot) : Prop :=
  left.station.val < right.station.val ∨
    left.station.val = right.station.val ∧ left.counter.val.val < right.counter.val.val

private theorem before_trans {left middle right : Dot} (first : Before left middle)
    (second : Before middle right) : Before left right := by
  unfold Before at *
  omega

private theorem compareDot_lt_iff (left right : Dot) : compareDot left right = .lt ↔ Before left right := by
  unfold compareDot Before
  cases order : compare left.station.val right.station.val with
  | lt =>
    have strict := Nat.compare_eq_lt.mp order
    simp only [true_iff]
    omega
  | eq =>
    have same := Nat.compare_eq_eq.mp order
    simp only [same, Nat.lt_irrefl, false_or, true_and]
    split <;> (try split) <;> simp_all
  | gt =>
    have strict := Nat.compare_eq_gt.mp order
    simp only [reduceCtorEq, false_iff]
    omega

private theorem compareDot_gt_iff (left right : Dot) : compareDot left right = .gt ↔ Before right left := by
  unfold compareDot Before
  cases order : compare left.station.val right.station.val with
  | lt =>
    have strict := Nat.compare_eq_lt.mp order
    simp only [reduceCtorEq, false_iff]
    omega
  | eq =>
    have same := Nat.compare_eq_eq.mp order
    simp only [same, Nat.lt_irrefl, false_or, true_and]
    split <;> (try split) <;> simp_all <;> omega
  | gt =>
    have strict := Nat.compare_eq_gt.mp order
    simp only [true_iff]
    omega

/-- Strict source-key ordering makes every stored pair observable by lookup. -/
def Ordered (entries : List (Dot × V)) : Prop :=
  entries.Pairwise (fun left right => Before left.1 right.1)

private theorem insertDot_cons (query : Dot) (value : V) (key : Dot) (held : V) (rest : List (Dot × V)) :
    insertDot query value ((key, held) :: rest) = match compareDot query key with
      | .lt => (query, value) :: (key, held) :: rest
      | .eq => (query, value) :: rest
      | .gt => (key, held) :: insertDot query value rest := by
  simp only [insertDot, seekDot]
  cases compareDot query key <;> rfl

theorem Ordered.insert {entries : List (Dot × V)} (ordered : Ordered entries) (query : Dot) (value : V) :
    Ordered (insertDot query value entries) := by
  induction entries with
  | nil => simp [insertDot, seekDot, Ordered]
  | cons head rest ih =>
    rcases head with ⟨key, held⟩
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    rw [insertDot_cons]
    cases order : compareDot query key with
    | lt =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ordered⟩
      intro pair member
      rcases List.mem_cons.mp member with rfl | member
      · exact (compareDot_lt_iff _ _).mp order
      · exact before_trans ((compareDot_lt_iff _ _).mp order) (before pair member)
    | eq =>
      have same := compareDot_eq order
      exact List.pairwise_cons.mpr ⟨same ▸ before, tail⟩
    | gt =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih tail⟩
      intro pair member
      rcases insertDot_mem member with rfl | member
      · exact (compareDot_gt_iff _ _).mp order
      · exact before pair member

theorem Ordered.lookup_iff {entries : List (Dot × V)} (ordered : Ordered entries) (query : Dot) (image : V) :
    lookupDot query entries = some image ↔ (query, image) ∈ entries := by
  refine ⟨lookupDot_mem, ?_⟩
  intro member
  induction entries with
  | nil => simp at member
  | cons head rest ih =>
    rcases head with ⟨key, held⟩
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp ordered
    simp only [lookupDot]
    rcases List.mem_cons.mp member with same | member
    · cases same
      simp [compareDot]
    · have strict := before (query, image) member
      rw [(compareDot_gt_iff _ _).mpr strict]
      exact ih tail member

/-- An insertion that reports no replacement retains every prior entry. -/
theorem insertDot_fresh_mem {query : Dot} {value : V} {entries : List (Dot × V)}
    (fresh : (seekDot query entries).2.1 = none) {pair : Dot × V} :
    pair ∈ insertDot query value entries ↔ pair = (query, value) ∨ pair ∈ entries := by
  refine ⟨insertDot_mem, ?_⟩
  intro member
  induction entries with
  | nil => simpa [insertDot, seekDot] using member
  | cons head rest ih =>
    rcases head with ⟨key, held⟩
    rw [insertDot_cons]
    simp only [seekDot] at fresh
    cases order : compareDot query key <;> simp only [order] at fresh ⊢
    · simpa [List.mem_cons, or_assoc, or_left_comm] using member
    · simp at fresh
    · rcases member with rfl | member
      · exact List.mem_cons_of_mem _ (ih fresh (Or.inl rfl))
      · rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih fresh (Or.inr member))

theorem UniqueImages.insert {entries : List (Dot × Dot)} (unique : UniqueImages entries)
    (query image : Dot) (fresh : ∀ old, (old, image) ∉ entries) :
    UniqueImages (insertDot query image entries) := by
  intro left shared leftMember right rightMember
  rcases insertDot_mem leftMember with same | old
  · cases same
    rcases insertDot_mem rightMember with same | old
    · exact (Prod.mk.inj same).1.symm
    · exact (fresh right old).elim
  · rcases insertDot_mem rightMember with same | old'
    · cases same
      exact (fresh left old).elim
    · exact unique left shared old right old'

private theorem seek_exact (query : Dot) (entries : List (Dot × V)) :
    VersionVector.CollectionModel.seek metis.dot.Dot.Insts.CoreCmpOrd query entries =
      ok (seekDot query entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      simp only [VersionVector.CollectionModel.seek, cmp_exact, bind_tc_ok]
      cases ordering : compareDot query key <;> simp_all [seekDot]
      cases seekDot query rest with | mk before tail => cases tail; rfl

/-- Dot-key insertion is total and retains the model's exact replacement position. -/
theorem insert_exact (query : Dot) (value : V)
    (map : alloc.collections.btree.map.BTreeMap Dot V Global) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        metis.dot.Dot.Insts.CoreCmpOrd map query value =
      ok ((seekDot query map.entries).2.1, { entries := insertDot query value map.entries }) := by
  simp [alloc.collections.btree.map.BTreeMap.insert, seek_exact, insertDot]
  cases seekDot query map.entries with | mk before tail => cases tail; rfl

/-- The generated map comparison and lookup retain the exact first-match image. -/
theorem compacted_lookup (map : Map) (dot : Dot) :
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Dot) metis.dot.Dot.Insts.CoreCmpOrd
        metis.dot.Dot.Insts.CoreCmpOrd map.compacted dot =
      ok (lookupDot dot map.compacted.entries) :=
  lookup_exact dot map.compacted.entries

/-- Sealed bounds make the actual subtraction and addition total and positive. -/
theorem affine_spec (live ceiling dot : Std.U64)
    (bounded : live.val ≤ ceiling.val) (above : ceiling.val < dot.val) :
    metis.rhapsody.refound.affine live ceiling dot
      ⦃ image => image.val = live.val + (dot.val - ceiling.val) ∧
        live.val < image.val ∧ image.val ≤ dot.val ⦄ := by
  obtain ⟨distance, subtracted, exactDistance⟩ := WP.spec_imp_exists
    (Std.U64.sub_spec (x := dot) (y := ceiling) (by scalar_tac))
  obtain ⟨image, added, exactImage⟩ := WP.spec_imp_exists
    (Std.U64.add_spec (x := live) (y := distance) (by scalar_tac))
  have lower : live ≤ ceiling := by scalar_tac
  have upper : ceiling < dot := by scalar_tac
  simp only [metis.rhapsody.refound.affine, lower, upper, massert, bind_tc_ok,
    subtracted, added]
  exact ⟨by omega, by omega, by omega⟩

/-- A compacted entry wins before any ceiling or affine read. -/
theorem translate_compacted (map : Map) (dot image : Dot)
    (found : lookupDot dot map.compacted.entries = some image) :
    metis.rhapsody.refound.RefoundMap.translate map dot = ok (some image) := by
  simp [metis.rhapsody.refound.RefoundMap.translate,
    metis.rhapsody.refound.lineage.RefoundMap.crossing, compacted_lookup, found,
    metis.rhapsody.refound.lineage.Crossing.image]

/-- An unmapped prefix identity has no image; no removal provenance is inferred. -/
theorem translate_unmapped (map : Map) (dot : Dot)
    (absent : lookupDot dot map.compacted.entries = none)
    (within : dot.counter.val.val ≤ (ceiling map dot).val) :
    metis.rhapsody.refound.RefoundMap.translate map dot = ok none := by
  have notAbove : ¬ (ceiling map dot).val < dot.counter.val.val := by omega
  simp [metis.rhapsody.refound.RefoundMap.translate,
    metis.rhapsody.refound.lineage.RefoundMap.crossing, compacted_lookup, absent,
    metis.dot.Dot.impl.station, metis.dot.Dot.impl.counter,
    core.num.nonzero.NonZero.get, MinervaExtract.NonZeroModel.denote,
    VersionVector.get_eq_pure,
    metis.rhapsody.refound.lineage.Crossing.image, show ¬ (VersionVector.getValue
      dot.station map.ceilings.counters.entries).val < dot.counter.val.val from notAbove]

/-- A window image preserves its station and lies strictly beyond the live range. -/
theorem translate_window (map : Map) (dot : Dot)
    (absent : lookupDot dot map.compacted.entries = none)
    (above : (ceiling map dot).val < dot.counter.val.val)
    (bounded : (live map dot).val ≤ (ceiling map dot).val) :
    metis.rhapsody.refound.RefoundMap.translate map dot
      ⦃ result => ∃ image : Dot, result = some image ∧ image.station = dot.station ∧
        image.counter.val.val = (live map dot).val +
          (dot.counter.val.val - (ceiling map dot).val) ∧
        (live map dot).val < image.counter.val.val ∧
        image.counter.val.val ≤ dot.counter.val.val ⦄ := by
  obtain ⟨counter, translated, value, positive, boundedImage⟩ := WP.spec_imp_exists
    (affine_spec (live map dot) (ceiling map dot) dot.counter.val bounded above)
  have nonzero : counter.val ≠ 0 := by omega
  let image : Dot := { station := dot.station, counter := ⟨counter, nonzero⟩ }
  have aboveScalar : dot.counter.val > ceiling map dot := by scalar_tac
  have returned : metis.rhapsody.refound.RefoundMap.translate map dot =
      ok (some image) := by
    simp only [metis.rhapsody.refound.RefoundMap.translate,
      metis.rhapsody.refound.lineage.RefoundMap.crossing, compacted_lookup,
      absent, bind_tc_ok, metis.dot.Dot.impl.station, metis.dot.Dot.impl.counter,
      core.num.nonzero.NonZero.get, MinervaExtract.NonZeroModel.denote,
      VersionVector.get_eq_pure]
    change (do
      let crossing ← (if dot.counter.val > ceiling map dot then do
        let entry ← alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
          (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32
          map.live dot.station
        let copied ← core.option.OptionShared0T.copied core.marker.CopyU64 entry
        let held ← lift (core.option.Option.unwrap_or copied 0#u64)
        let shifted ← metis.rhapsody.refound.affine held (ceiling map dot) dot.counter.val
        let nonzero ← core.num.nonzero.NonZero.new
          U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner shifted
        core.option.Option.map_or
          metis.rhapsody.refound.lineage.RefoundMap.crossing.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU64NonZeroU64InnerCrossing
          nonzero metis.rhapsody.refound.lineage.Crossing.Unmapped dot
        else ok metis.rhapsody.refound.lineage.Crossing.Unmapped)
      metis.rhapsody.refound.lineage.Crossing.image crossing) = _
    rw [if_pos aboveScalar]
    simp only [alloc.collections.btree.map.BTreeMap.get,
      VersionVector.lookup_eq_pure, bind_tc_ok, core.option.OptionShared0T.copied,
      core.option.Option.unwrap_or, lift, bind_assoc_eq]
    have arithmetic := translated
    unfold live VersionVector.getValue MinervaExtract.OrderedEntries.get at arithmetic
    cases entry : MinervaExtract.OrderedEntries.lookup map.live.entries dot.station
    all_goals simp only [entry, Option.getD_none, Option.getD_some] at arithmetic
    all_goals simp only [VersionVector.lookupPure, entry, arithmetic, bind_tc_ok]
    all_goals simp [core.num.nonzero.NonZero.new, MinervaExtract.NonZeroModel.mk?, nonzero,
      core.option.Option.map_or,
      metis.rhapsody.refound.lineage.RefoundMap.crossing.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU64NonZeroU64InnerCrossing.call_once,
      metis.dot.Dot.impl.station, metis.dot.Dot.new,
      metis.rhapsody.refound.lineage.Crossing.image, image]
  simp only [returned, spec_ok]
  exact ⟨image, rfl, rfl, value, positive, boundedImage⟩

/-- The returned image identifies its source branch and exact machine coordinates. -/
inductive Image (map : Map) (dot : Dot) : Option Dot → Prop
  | compacted (image : Dot)
      (found : lookupDot dot map.compacted.entries = some image) : Image map dot (some image)
  | unmapped (absent : lookupDot dot map.compacted.entries = none)
      (within : dot.counter.val.val ≤ (ceiling map dot).val) : Image map dot none
  | window (image : Dot) (absent : lookupDot dot map.compacted.entries = none)
      (above : (ceiling map dot).val < dot.counter.val.val)
      (station : image.station = dot.station)
      (counter : image.counter.val.val = (live map dot).val +
        (dot.counter.val.val - (ceiling map dot).val))
      (beyondLive : (live map dot).val < image.counter.val.val)
      (bounded : image.counter.val.val ≤ dot.counter.val.val) : Image map dot (some image)

/-- Total translation requires the sealed live-count bound at the queried station. -/
theorem translate_spec (map : Map) (dot : Dot)
    (bounded : (live map dot).val ≤ (ceiling map dot).val) :
    metis.rhapsody.refound.RefoundMap.translate map dot ⦃ Image map dot ⦄ := by
  cases found : lookupDot dot map.compacted.entries with
  | some image =>
      rw [translate_compacted map dot image found]
      exact Image.compacted image found
  | none =>
      by_cases above : (ceiling map dot).val < dot.counter.val.val
      · apply WP.spec_mono (translate_window map dot found above bounded)
        rintro result ⟨image, rfl, station, counter, beyondLive, boundedImage⟩
        exact Image.window image found above station counter beyondLive boundedImage
      · have within : dot.counter.val.val ≤ (ceiling map dot).val := by omega
        rw [translate_unmapped map dot found within]
        exact Image.unmapped found within

/-- Each algebraic image witness determines the exact successful source return. -/
theorem Image.returns {map : Map} {dot : Dot} {image : Option Dot}
    (admitted : Image map dot image) :
    metis.rhapsody.refound.RefoundMap.translate map dot = ok image := by
  cases admitted with
  | compacted image found => exact translate_compacted map dot image found
  | unmapped absent within => exact translate_unmapped map dot absent within
  | window image absent above station counter beyondLive bounded =>
      have liveBound : (live map dot).val ≤ (ceiling map dot).val := by omega
      obtain ⟨result, returned, actual, outcome, actualStation, actualCounter, _⟩ := WP.spec_imp_exists
        (translate_window map dot absent above liveBound)
      have sameCounter : actual.counter = image.counter := by
        apply Subtype.ext
        apply UScalar.eq_of_val_eq
        exact actualCounter.trans counter.symm
      have sameStation : actual.station = image.station := actualStation.trans station.symm
      have same : actual = image := by cases actual; cases image; simp_all
      simpa [outcome, same] using returned

/-- Queried map bounds make algebraic images equivalent to generated return values. -/
theorem translate_iff (map : Map) (dot : Dot)
    (bounded : (live map dot).val ≤ (ceiling map dot).val) (image : Option Dot) :
    metis.rhapsody.refound.RefoundMap.translate map dot = ok image ↔ Image map dot image := by
  constructor
  · intro returned
    have admitted := translate_spec map dot bounded
    rw [returned] at admitted
    exact admitted
  · exact Image.returns

/-- The compacted prefix is station-preserving, bounded, and injective on successful lookup. -/
structure CompactedLaw (map : Map) : Prop where
  range : ∀ dot image, lookupDot dot map.compacted.entries = some image →
    image.station = dot.station ∧ image.counter.val.val ≤ (live map dot).val
  injective : ∀ left right image,
    lookupDot left map.compacted.entries = some image →
    lookupDot right map.compacted.entries = some image → left = right

/-- The accepted table covers every live image and stores only sources inside their cut. -/
structure CompactedDomain (map : Map) : Prop where
  ordered : Ordered map.compacted.entries
  source : ∀ old image, lookupDot old map.compacted.entries = some image →
    old.counter.val.val ≤ (ceiling map old).val
  complete : ∀ image : Dot, image.counter.val.val ≤ (live map image).val →
    ∃ old, lookupDot old map.compacted.entries = some image

/-- Entry invariants suffice for every successful lookup, independently of table ordering. -/
theorem CompactedLaw.of_entries (map : Map) (unique : UniqueImages map.compacted.entries)
    (range : ∀ dot image, (dot, image) ∈ map.compacted.entries →
      image.station = dot.station ∧ image.counter.val.val ≤ (live map dot).val) : CompactedLaw map :=
  ⟨fun dot image found => range dot image (lookupDot_mem found),
    fun left right image before after =>
      unique left image (lookupDot_mem before) right (lookupDot_mem after)⟩

/-- The live-prefix bound separates compacted images from the injective affine window. -/
theorem CompactedLaw.image_injective {map : Map} (law : CompactedLaw map)
    {left right image : Dot} (before : Image map left (some image))
    (after : Image map right (some image)) : left = right := by
  cases before with
  | compacted _ found =>
      cases after with
      | compacted _ found' => exact law.injective left right image found found'
      | window _ absent above station counter beyond bounded =>
          obtain ⟨sameStation, within⟩ := law.range left image found
          have same := sameStation.symm.trans station
          simp only [live, same] at within
          exact (Nat.not_le_of_gt beyond within).elim
  | window _ absent above station counter beyond bounded =>
      cases after with
      | compacted _ found =>
          obtain ⟨sameStation, within⟩ := law.range right image found
          have same := sameStation.symm.trans station
          simp only [live, same] at within
          exact (Nat.not_le_of_gt beyond within).elim
      | window _ absent' above' station' counter' beyond' bounded' =>
          have same := station.symm.trans station'
          have counters : left.counter.val.val = right.counter.val.val := by
            simp only [live, ceiling, same] at above above' counter counter'
            omega
          have counterEq : left.counter = right.counter := Subtype.ext (UScalar.eq_of_val_eq counters)
          cases left
          cases right
          simp_all

end EpochBasis.Refound

/-- info: 'EpochBasis.Refound.cmp_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.cmp_exact

/-- info: 'EpochBasis.Refound.compacted_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.compacted_lookup

/-- info: 'EpochBasis.Refound.affine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.affine_spec

/-- info: 'EpochBasis.Refound.translate_compacted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.translate_compacted

/-- info: 'EpochBasis.Refound.translate_unmapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.translate_unmapped

/-- info: 'EpochBasis.Refound.translate_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.translate_window

/-- info: 'EpochBasis.Refound.translate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.translate_spec

/-- info: 'EpochBasis.Refound.insert_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.insert_exact

/-- info: 'EpochBasis.Refound.Image.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.Image.returns

/-- info: 'EpochBasis.Refound.translate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.translate_iff

/-- info: 'EpochBasis.Refound.lookupDot_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.lookupDot_mem

/-- info: 'EpochBasis.Refound.insertDot_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.insertDot_mem

/-- info: 'EpochBasis.Refound.UniqueImages.insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.UniqueImages.insert

/-- info: 'EpochBasis.Refound.CompactedLaw.of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.CompactedLaw.of_entries

/-- info: 'EpochBasis.Refound.CompactedLaw.image_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.CompactedLaw.image_injective

/-- info: 'EpochBasis.Refound.Ordered.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.Ordered.insert

/-- info: 'EpochBasis.Refound.Ordered.lookup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.Ordered.lookup_iff

/-- info: 'EpochBasis.Refound.insertDot_fresh_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.insertDot_fresh_mem

/-- info: 'EpochBasis.Refound.lookup_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Refound.lookup_exact

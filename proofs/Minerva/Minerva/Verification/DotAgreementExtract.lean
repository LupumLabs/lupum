import DotFun.Agreement.Funs
import Minerva.Verification.DotAgreementScan

/-! Total correctness of the generated agreement scan under the executable
ordered-map and shared-iterator contracts. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva.Agreement.metis.agreement

noncomputable section

namespace Minerva.Verification.DotAgreement.Extracted

open DotFunCausalMerge DotFunCausalMergeEntries DeliveryProjection EffectTransport Scan
local instance : LinearOrder Dot := dotOrder
local notation "readAt" => DotFunCausalMergeEntries.read
local notation "dotOrd" => minerva.Agreement.metis.dot.Dot.Insts.CoreCmpOrd
local notation "borrowDot" => minerva.Agreement.core.borrow.Borrow.Blanket Dot
open scoped Classical

variable {V : Type} {p : Prefix V} {a : Book V}

/-- The marker is unique, and the scan retains no row at or above it. -/
structure Represents (p : Prefix V) (a : Book V) : Prop where
  ordered : Ordered p.agreed.entries
  below : ∀ row ∈ p.agreed.entries, ∀ c, p.first = some c → row.1 < c
  cell : ∀ d, a d = if p.first = some d then .conflict else rows p.agreed.entries d

theorem Represents.conflict (h : Represents p a) (d : Dot) :
    a d = .conflict ↔ p.first = some d := by
  rw [h.cell]
  split
  · simp_all
  · unfold rows
    cases readAt d p.agreed.entries <;> simp_all

private theorem accessible (h : Represents p a) (d : Dot) :
    Clear a d ↔ ∀ c, p.first = some c → d < c := by
  constructor
  · exact fun ok c hc => lt_of_not_ge fun le => ok c le ((h.conflict _).mpr hc)
  · exact fun ok c le bad => le.not_gt (ok c ((h.conflict _).mp bad))

private theorem blocked (eq : core.cmp.Eq V) (h : Represents p a) (d : Dot) :
    Prefix.blocked eq p d = ok (decide (¬ Clear a d)) := by
  rw [accessible h, Prefix.blocked]
  cases first : p.first with
  | none => simp
  | some c =>
    rcases lt_trichotomy c d with lt | rfl | gt <;>
      simp [minerva.Agreement.core.cmp.PartialOrd.le.default,
        core.cmp.PartialOrd.le_body,
        minerva.metis.dot.Dot.Insts.CoreCmpPartialOrdDot.partial_cmp, source_cmp,
        compare_lt_iff_lt, *] <;> grind

private theorem split_exact (d : Dot) {xs : List (Dot × V)} (ordered : Ordered xs) :
    ∃ rest, minerva.Agreement.splitEntries dotOrd borrowDot d xs =
      ok (xs.filter (fun row => decide (row.1 < d)), rest) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons row tail ih =>
    obtain ⟨later, sorted⟩ := List.pairwise_cons.mp ordered
    by_cases lt : row.1 < d
    · obtain ⟨rest, ret⟩ := ih sorted
      refine ⟨rest, ?_⟩
      simp [minerva.Agreement.splitEntries, core.borrow.Borrow.Blanket.borrow,
        source_cmp, compare_lt_iff_lt.mpr lt, ret, lt]
    · have empty : tail.filter (fun r => decide (r.1 < d)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun r mem => by simpa using (not_lt.mpr ((le_of_not_gt lt).trans (later r mem).le))
      refine ⟨row :: tail, ?_⟩
      have ne := mt (compare_lt_iff_lt (a := row.1) (b := d)).mp lt
      rw [List.filter_cons_of_neg (by simpa using lt), empty]
      cases cmp : compare row.1 d with
      | lt => exact (ne cmp).elim
      | eq | gt => simp [minerva.Agreement.splitEntries, core.borrow.Borrow.Blanket.borrow,
          source_cmp, cmp]

private theorem truncate (eq : core.cmp.Eq V) (h : Represents p a) {d : Dot} (clear : Clear a d) :
    ∃ q, Prefix.truncate eq p d = ok q ∧ Represents q (clip a d) := by
  obtain ⟨rest, ret⟩ := split_exact d h.ordered
  let kept := p.agreed.entries.filter (fun row => decide (row.1 < d))
  refine ⟨⟨⟨kept⟩, some d⟩, ?_, ordered_filter (fun e => decide (e < d)) h.ordered, ?_, ?_⟩
  · simp [Prefix.truncate, minerva.Agreement.alloc.collections.btree.map.BTreeMap.split_off,
      ret, minerva.Agreement.core.mem.drop, kept]
  · intro row mem c first
    cases first
    exact of_decide_eq_true (List.mem_filter.mp mem).2
  · intro e
    have rd := read_filter (fun q => decide (q < d)) h.ordered e
    change clip a d e = if some d = some e then .conflict else rows kept e
    by_cases lt : e < d
    · have earlier : p.first ≠ some e := fun found => clear e lt.le ((h.conflict _).mpr found)
      simp [clip, lt, h.cell, earlier, rows, kept, rd, ne_of_gt lt]
    · simp [clip, lt, rows, kept, rd, eq_comm]

private theorem install (h : Represents p a) {d : Dot} (clear : Clear a d) (v : V) :
    Represents ⟨⟨write d v p.agreed.entries⟩, p.first⟩ (Function.update a d (.live v)) := by
  refine ⟨ordered_write d v h.ordered, ?_, ?_⟩
  · intro row mem c first
    rcases write_keys d v _ row mem with same | ⟨old, member, atKey⟩
    · rw [same]
      exact (accessible h d).mp clear c first
    · rw [← atKey]
      exact h.below _ member c first
  · intro e
    have ne : p.first ≠ some d := fun found => clear d le_rfl ((h.conflict _).mpr found)
    by_cases same : e = d
    · subst e
      simp [rows, read_write, ne]
    · rw [Function.update_of_ne same, h.cell]
      simp [rows, read_write, same]

variable [DecidableEq V]

/-- Equality on payloads terminates and reflects the equality used by the book. -/
def ExactEq (eq : core.cmp.Eq V) : Prop :=
  ∀ x y, eq.partialEqInst.eq x y = ok (decide (x = y))

private theorem binding {eq : core.cmp.Eq V} (law : ExactEq eq)
    (h : Represents p a) {d : Dot} (clear : Clear a d) (v : V) :
    ∃ proceed q, Prefix.step eq p d v = ok (proceed, q) ∧
      Represents q (step a d (.live v)) ∧
      (proceed = true ↔ step a d (.live v) d ≠ .conflict) := by
  have ne : p.first ≠ some d := fun found => clear d le_rfl ((h.conflict _).mpr found)
  obtain ⟨before, found, after, returned, observed, rebuild⟩ := seek_normal d p.agreed.entries
  change VersionVector.CollectionModel.seek dotOrd d p.agreed.entries =
    ok (before, found, after) at returned
  have lookup := h.cell d
  rw [if_neg ne, rows, ← observed] at lookup
  rw [Prefix.step, blocked eq h, step, if_pos clear, lookup]
  cases found with
  | none =>
    refine ⟨true, _, ?_, install h clear v, ?_⟩
    · simp [clear, minerva.Agreement.alloc.collections.btree.map.BTreeMap.entry,
        alloc.collections.btree.map.BTreeMap.entry, returned,
        alloc.collections.btree.map.entry.VacantEntry.insert, VersionVector.CollectionModel.rebuild,
        rebuild]
    · simp [Cell.combine]
  | some held =>
    have same := write_read d held p.agreed.entries observed.symm
    simp only [clear, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, ite_false,
      minerva.Agreement.alloc.collections.btree.map.BTreeMap.entry,
      alloc.collections.btree.map.BTreeMap.entry, returned,
      alloc.collections.btree.map.entry.OccupiedEntry.get, law _ _]
    by_cases equal : held = v
    · subst v
      exact ⟨true, p, by simp [VersionVector.CollectionModel.rebuild, rebuild, same],
        by simpa [Cell.combine, same] using install h clear held,
        by simp [Cell.combine]⟩
    · obtain ⟨q, ret, rep⟩ := truncate eq h clear
      exact ⟨false, q, by simp [equal, VersionVector.CollectionModel.rebuild, rebuild, same, ret],
        by simpa [Cell.combine, equal] using rep,
        by simp [Cell.combine, equal, clip]⟩


private theorem loop_exact {eq : core.cmp.Eq V} (law : ExactEq eq)
    (h : Represents p a) (xs : List (Dot × V)) :
    ∃ q, Prefix.combine_loop eq ⟨xs⟩ p = ok q ∧ Represents q (walk a xs) := by
  induction xs generalizing p a with
  | nil =>
    refine ⟨p, ?_, h⟩
    unfold Prefix.combine_loop
    rw [loop]
    rfl
  | cons row tail ih =>
    obtain ⟨d, v⟩ := row
    unfold Prefix.combine_loop
    rw [loop]
    simp only [Prefix.combine_loop.body, bind_tc_ok, walk,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
    by_cases clear : Clear a d
    · obtain ⟨proceed, q, ret, rep, more⟩ := binding law h clear v
      cases proceed
      · have bad := not_ne_iff.mp (mt more.mpr (by decide))
        exact ⟨q, by simp [ret], by simpa [clear, bad] using rep⟩
      · have good := more.mp rfl
        obtain ⟨r, finished, out⟩ := ih rep
        exact ⟨r, by
          simp [ret]
          exact finished, by simpa [clear, good] using out⟩
    · exact ⟨p, by simp [Prefix.step, blocked eq h, clear], by simpa [clear] using h⟩

private theorem start {eq : core.cmp.Eq V} (h : Represents p a) (first : Option Dot) :
    ∃ q, (match first with
      | none => ok p
      | some d => do
        let b ← Prefix.blocked eq p d
        if b then ok p else Prefix.truncate eq p d) = ok q ∧
      Represents q (Scan.truncate a first) := by
  cases first with
  | none => exact ⟨p, rfl, h⟩
  | some d =>
    by_cases clear : Clear a d
    · obtain ⟨q, ret, rep⟩ := truncate eq h clear
      refine ⟨q, by simp [blocked eq h, clear, ret], ?_⟩
      have clash : (a d).combine .conflict = .conflict := by cases a d <;> rfl
      simpa [Scan.truncate, step, clear, clash] using rep
    · exact ⟨p, by simp [blocked eq h, clear], by simpa [Scan.truncate, step, clear] using h⟩

private theorem marker_rows (h : Represents p a) :
    combine (marker p.first) (rows p.agreed.entries) = a := by
  funext d
  rw [h.cell, combine]
  cases p.first with
  | none => simp [marker, Cell.combine]
  | some first =>
    by_cases same : first = d
    · subst first
      cases rows p.agreed.entries d <;> simp [marker, mark, Cell.combine]
    · simp [marker, mark, same, Ne.symm same, Cell.combine]

/-- The state retained by the generated methods represents the original
batch, even after independent scans have been combined. -/
def Summarizes (s : DotAgreement V) (xs : List (Frame V)) : Prop :=
  Represents s.state (summarize xs)

theorem new_exact (V : Type) [DecidableEq V] :
    ∃ s, DotAgreement.new V = ok s ∧ Summarizes s [] := by
  refine ⟨⟨⟨⟨[]⟩, none⟩⟩, rfl, by simp [Ordered], by simp, ?_⟩
  intro d
  simp [summarize, trim, collect, rows, DotFunCausalMergeEntries.read]

theorem observe_exact {eq : core.cmp.Eq V} (law : ExactEq eq)
    {s : DotAgreement V} {xs : List (Frame V)} (h : Summarizes s xs)
    {m : Frame V} (ordered : Canonical m.1) :
    ∃ r, minerva.Agreement.metis.agreement.DotAgreement.observe eq s m.1 = ok r ∧ Summarizes r (xs ++ [m]) := by
  have shared : ExactEq (minerva.Agreement.Shared0A.Insts.CoreCmpEq eq) := law
  obtain ⟨q, ret, rep⟩ := loop_exact shared h m.1.entries.entries
  rw [Scan.observe_exact xs ordered] at rep
  refine ⟨⟨q⟩, ?_, rep⟩
  -- Under the shared iterator contract both generated loops reduce to
  -- the same term. This conversion checks the observation body too.
  change (do
    let state ← Prefix.combine_loop (minerva.Agreement.Shared0A.Insts.CoreCmpEq eq)
      ⟨m.1.entries.entries⟩ s.state
    ok (DotAgreement.mk state)) = _
  rw [ret]
  rfl

theorem combine_exact {eq : core.cmp.Eq V} (law : ExactEq eq)
    {s t : DotAgreement V} {xs ys : List (Frame V)}
    (left : Summarizes s xs) (right : Summarizes t ys) :
    ∃ r, minerva.Agreement.metis.agreement.DotAgreement.combine eq s t = ok r ∧ Summarizes r (xs ++ ys) := by
  let shared := minerva.Agreement.Shared0A.Insts.CoreCmpEq eq
  obtain ⟨q, bound, rep⟩ := start (eq := shared) left t.state.first
  obtain ⟨r, ret, result⟩ := loop_exact (eq := shared) law rep t.state.agreed.entries
  have combined := Scan.combine_exact xs ys t.state.first t.state.agreed.entries
    (Represents.ordered right) (marker_rows right)
  refine ⟨⟨r⟩, ?_, ?_⟩
  · unfold minerva.Agreement.metis.agreement.DotAgreement.combine Prefix.combine
    cases first : t.state.first <;> rw [first] at bound <;>
      simp only [shared] at bound ret <;>
      simp [bound, ret, SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  · unfold Summarizes
    rw [← combined]
    exact result

theorem first_exact {s : DotAgreement V} {xs : List (Frame V)} (h : Summarizes s xs) (d : Dot) :
    DotAgreement.first_conflict s = ok (some d) ↔ First (collect xs) d := by
  rw [← trim_conflict, ← show summarize xs = trim (collect xs) from rfl, Represents.conflict h]
  simp [DotAgreement.first_conflict]

theorem byte_delivery {s : DotAgreement Std.U8} {xs : List (Frame Std.U8)}
    (h : Summarizes s xs) (valid : ∀ a ∈ xs, Valid a) :
    DotAgreement.first_conflict s = ok none ↔
      ∀ a ∈ xs, ∀ b ∈ xs, DeliveryAudit.SameResult CapturedDelivery.bytes a b := by
  rw [← generated_iff valid]
  simp only [DotAgreement.first_conflict, Result.ok.injEq, Represents.conflict h]
  cases s.state.first <;> simp


/-- Sequence calls to the extracted public API on the live components. -/
def scan (eq : core.cmp.Eq V) (s : DotAgreement V) :
    List (Frame V) → Result (DotAgreement V)
  | [] => ok s
  | m :: ms => do
    let t ← minerva.Agreement.metis.agreement.DotAgreement.observe eq s m.1
    scan eq t ms

theorem scan_exact {eq : core.cmp.Eq V} (law : ExactEq eq)
    {s : DotAgreement V} {xs : List (Frame V)} (h : Summarizes s xs)
    {ys : List (Frame V)} (ordered : ∀ m ∈ ys, Canonical m.1) :
    ∃ t, scan eq s ys = ok t ∧ Summarizes t (xs ++ ys) := by
  induction ys generalizing xs s with
  | nil => exact ⟨s, rfl, by simpa using h⟩
  | cons m ms ih =>
    obtain ⟨r, ret, rep⟩ := observe_exact law h (ordered m List.mem_cons_self)
    obtain ⟨t, finish, result⟩ := ih rep (fun n hn => ordered n (List.mem_cons_of_mem m hn))
    exact ⟨t, by simpa [scan, ret] using finish, by simpa using result⟩

def audit (xs : List (Frame Std.U8)) : Result (Option Dot) := do
  let s ← DotAgreement.new Std.U8
  let t ← scan core.cmp.EqU8 s xs
  DotAgreement.first_conflict t

theorem audit_exact {xs : List (Frame Std.U8)} (ordered : ∀ m ∈ xs, Canonical m.1) :
    ∃ answer, audit xs = ok answer ∧ ∀ d, answer = some d ↔ summarize xs d = .conflict := by
  obtain ⟨s, initial, empty⟩ := new_exact Std.U8
  have law : ExactEq core.cmp.EqU8 := fun _ _ => rfl
  obtain ⟨t, finish, result⟩ := scan_exact law empty ordered
  rw [List.nil_append] at result
  exact ⟨t.state.first, by simp [audit, initial, finish, DotAgreement.first_conflict],
    fun d => (Represents.conflict result d).symm⟩

end Minerva.Verification.DotAgreement.Extracted

/-- info: 'Minerva.Verification.DotAgreement.Extracted.Represents.conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.Represents.conflict

/-- info: 'Minerva.Verification.DotAgreement.Extracted.new_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.new_exact

/-- info: 'Minerva.Verification.DotAgreement.Extracted.observe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.observe_exact

/-- info: 'Minerva.Verification.DotAgreement.Extracted.combine_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.combine_exact

/-- info: 'Minerva.Verification.DotAgreement.Extracted.first_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.first_exact

/-- info: 'Minerva.Verification.DotAgreement.Extracted.byte_delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.byte_delivery

/-- info: 'Minerva.Verification.DotAgreement.Extracted.scan_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.scan_exact

/-- info: 'Minerva.Verification.DotAgreement.Extracted.audit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Extracted.audit_exact

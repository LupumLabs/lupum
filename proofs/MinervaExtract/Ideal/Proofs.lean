/- Contract-relative proofs for the extracted one-step FIFO release.

   The generated graph is the shipped `Ideal::pop_ready_event` at
   `Ideal<u64, Fifo>`: the index chooser, `swap_remove`, the FIFO advance,
   and witness minting, translated through the reviewed rasura marker
   erasure (R-172). The proofs state the one-step contract against pure
   observations: `choose` is the first stamp-minimal deliverable index,
   quiescence is its absence, removal is `swapRemovePure`, and progress
   moves by exactly one FIFO transition for the released occurrence. -/
import Fifo.Semantics
import Ideal.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace IdealRelease

abbrev Key := Fifo.Key
abbrev Value := Fifo.Value
abbrev Vector := metis.version_vector.VersionVector
abbrev Ev := metis.event.Event Std.U64 Std.U64
abbrev State := metis.ideal.Ideal Std.U64 metis.gate.fifo.Fifo Std.U64 Vector
abbrev Witness :=
  metis.ideal.released.Released Std.U64 metis.gate.fifo.Fifo Std.U64 Vector
abbrev fifo := metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector

/-! ## The ordered finite-map bridge

The generated release graph has its own collection model. These lemmas
connect that graph to the shared pure FIFO transition semantics. -/

private theorem lookup_eq (entries : List (Key × Value)) (query : Key) :
    Ideal.CollectionModel.lookup (core.borrow.Borrow.Blanket Key)
      core.cmp.OrdU32 query entries =
      ok (Fifo.held entries query) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : query.val < heldKey.val
      · have hcmp : compare query.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [Ideal.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
          core.cmp.impls.OrdU32.cmp, hcmp, Fifo.held, hlt]
      · by_cases heq : query.val = heldKey.val
        · have hcmp : compare query.val heldKey.val = .eq :=
            Nat.compare_eq_eq.mpr heq
          simp [Ideal.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
            core.cmp.impls.OrdU32.cmp, heq, Fifo.held]
        · have hgt : heldKey.val < query.val := by omega
          have hcmp : compare query.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [Ideal.CollectionModel.lookup, core.borrow.Borrow.Blanket.borrow,
            core.cmp.impls.OrdU32.cmp, hcmp, ih, Fifo.held, hlt, heq]

private theorem get_eq (vector : Vector) (sender : Key) :
    metis.version_vector.VersionVector.get vector sender =
      ok (Fifo.counter vector.counters.entries sender) := by
  unfold metis.version_vector.VersionVector.get
    alloc.collections.btree.map.BTreeMap.get
  rw [lookup_eq]
  change _ = ok (MinervaExtract.OrderedEntries.get
    vector.counters.entries sender)
  unfold MinervaExtract.OrderedEntries.get
  cases hHeld : Fifo.held vector.counters.entries sender <;>
    simp [hHeld, core.option.OptionShared0T.copied,
      core.option.Option.unwrap_or]

private theorem seek_eq (key : Key) (entries : List (Key × Value)) :
    Ideal.CollectionModel.seek core.cmp.OrdU32 key entries =
      ok (Fifo.seekPure key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases hlt : key.val < heldKey.val
      · have hcmp : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr hlt
        simp [Ideal.CollectionModel.seek, Fifo.seekPure,
          core.cmp.impls.OrdU32.cmp,
          hlt, hcmp]
      · by_cases heq : key.val = heldKey.val
        · simp [Ideal.CollectionModel.seek, Fifo.seekPure,
            core.cmp.impls.OrdU32.cmp, heq]
        · have hgt : heldKey.val < key.val := by omega
          have hcmp : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr hgt
          simp [Ideal.CollectionModel.seek, core.cmp.impls.OrdU32.cmp, hcmp, ih]
          rcases hrest : Fifo.seekPure key rest with ⟨before, found, after⟩
          simp [hlt, heq, hrest]

private theorem btree_insert_eq (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU32 { entries := entries } key value =
      ok ((Fifo.seekPure key entries).2.1,
        { entries := Fifo.insertValue key value entries }) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_eq]
  rcases hsplit : Fifo.seekPure key entries with ⟨before, found, after⟩
  simp only [bind_tc_ok]
  have rebuilt := Fifo.seekPure_insertValue key value entries
  simp [hsplit] at rebuilt
  simp [rebuilt]

private theorem advance_eq (vector : Vector) (sender : Key) (seq : Value) :
    metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.advance
        vector sender seq =
      ok ⟨⟨Fifo.advancePure sender seq vector.counters.entries⟩⟩ := by
  obtain ⟨⟨entries⟩⟩ := vector
  unfold metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.advance
    metis.version_vector.VersionVector.observe
  rw [get_eq]
  simp only [bind_tc_ok]
  split
  · rename_i advances
    rw [btree_insert_eq]
    have fires : (Fifo.counter entries sender).val < seq.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, fires]
  · rename_i stays
    have holds : ¬(Fifo.counter entries sender).val < seq.val := by scalar_tac
    simp [MinervaExtract.OrderedEntries.observe, holds]

/-! ## The pure release observations -/

/-- The station projection: the low 32 bits of the stamp. -/
def stationOf (stamp : Std.U128) : Key :=
  UScalar.cast .U32 (stamp &&& 4294967295#u128)

private theorem station_id_eq (stamp : Std.U128) :
    kairos.stamp.Kairos.station_id stamp = ok (stationOf stamp) := by
  unfold kairos.stamp.Kairos.station_id
  rfl

/-- The FIFO deliverability observation: the event carries its sender's
    next sequence number, and the watermark is below the counter ceiling. -/
def deliverableB (entries : List (Key × Value)) (event : Ev) : Bool :=
  let before := Fifo.counter entries (stationOf event.stamp)
  decide (before.val < Std.U64.max ∧ event.deps.val = before.val + 1)

private theorem deliverable_eq (vector : Vector) (sender : Key) (seq : Value) :
    metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.deliverable
        vector sender seq =
      ok (decide ((Fifo.counter vector.counters.entries sender).val < Std.U64.max ∧
        seq.val = (Fifo.counter vector.counters.entries sender).val + 1)) := by
  unfold
    metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.deliverable
  rw [get_eq]
  simp only [bind_tc_ok, lift]
  generalize hnext :
    U64.checked_add (Fifo.counter vector.counters.entries sender) 1#u64 = next
  have hspec :=
    U64.checked_add_bv_spec (Fifo.counter vector.counters.entries sender) 1#u64
  rw [hnext] at hspec
  cases next with
  | none =>
      have hceiling :
          (Fifo.counter vector.counters.entries sender).val = Std.U64.max := by
        scalar_tac
      simp [hceiling]
  | some next =>
      rcases hspec with ⟨hBound, hValue, _⟩
      simp only []
      congr 1
      by_cases hseq : seq.val = (Fifo.counter vector.counters.entries sender).val + 1
      · have : seq = next := by
          apply UScalar.eq_of_val_eq
          scalar_tac
        simp [this]
        scalar_tac
      · have : seq ≠ next := by
          intro h
          apply hseq
          have := UScalar.val_eq_of_eq h
          scalar_tac
        simp [this, hseq]

private theorem is_deliverable_eq (progress : Vector)
    (pending : alloc.vec.Vec Ev) (event : Ev) :
    metis.ideal.Ideal.is_deliverable fifo
        ⟨progress, pending⟩ event =
      ok (deliverableB progress.counters.entries event) := by
  unfold metis.ideal.Ideal.is_deliverable
  rw [station_id_eq]
  simp only [bind_tc_ok]
  rw [deliverable_eq]
  rfl

private theorem le_eq (first : Std.U128) (second : Std.U128) :
    core.cmp.PartialOrd.le.default
        kairos.stamp.Kairos.Insts.CoreCmpPartialOrdKairos.partial_cmp first
        second =
      ok (decide (first.val ≤ second.val)) := by
  unfold core.cmp.PartialOrd.le.default core.cmp.PartialOrd.le_body
    kairos.stamp.Kairos.Insts.CoreCmpPartialOrdKairos.partial_cmp
    kairos.stamp.Kairos.Insts.CoreCmpOrd.cmp
  simp only [bind_tc_ok]
  rcases Nat.lt_trichotomy first.val second.val with hlt | heq | hgt
  · have : compare first.val second.val = .lt := Nat.compare_eq_lt.mpr hlt
    simp [core.cmp.impls.OrdU128.cmp, this]
    omega
  · have : compare first.val second.val = .eq := Nat.compare_eq_eq.mpr heq
    simp [core.cmp.impls.OrdU128.cmp, this]
    omega
  · have : compare first.val second.val = .gt := Nat.compare_eq_gt.mpr hgt
    simp [core.cmp.impls.OrdU128.cmp, this]
    omega

/-! ## The canonical chooser -/

private instance : Inhabited Ev := ⟨⟨0#u128, 0#u64, 0#u64⟩⟩

/-- The chooser scan from index `start` with running best index `best`:
    the exact pure spelling of the shipped selection loop. A candidate
    replaces the best only on a strictly smaller stamp, so the first
    minimal index wins. -/
def chooseFrom (entries : List (Key × Value)) (pending : List Ev)
    (best : Option Nat) (start : Nat) : Option Nat :=
  if h : start < pending.length then
    chooseFrom entries pending
      (if deliverableB entries pending[start] then
        match best with
        | none => some start
        | some current =>
            if pending[current]!.stamp.val ≤ pending[start].stamp.val then
              some current
            else some start
      else best)
      (start + 1)
  else best
termination_by pending.length - start

/-- The canonical chooser: the first stamp-minimal deliverable index. -/
def choose (entries : List (Key × Value)) (pending : List Ev) : Option Nat :=
  chooseFrom entries pending none 0

/-- The running best is the first stamp-minimal deliverable index of the
    scanned prefix. -/
private def Best (entries : List (Key × Value)) (pending : List Ev)
    (best : Option Nat) (start : Nat) : Prop :=
  (∀ current ∈ best,
    current < start ∧
    ∃ hcurrent : current < pending.length,
      deliverableB entries pending[current] ∧
      (∀ j, j < start → ∀ hj : j < pending.length,
        deliverableB entries pending[j] →
        pending[current].stamp.val ≤ pending[j].stamp.val) ∧
      (∀ j, j < current → ∀ hj : j < pending.length,
        deliverableB entries pending[j] →
        pending[current].stamp.val < pending[j].stamp.val)) ∧
  (best = none →
    ∀ j, j < start → ∀ hj : j < pending.length,
      ¬deliverableB entries pending[j])

/-- What the chooser returns: nothing exactly at quiescence, otherwise the
    first stamp-minimal deliverable index. -/
private theorem chooseFrom_correct (entries : List (Key × Value))
    (pending : List Ev) :
    ∀ start best, Best entries pending best start →
    match chooseFrom entries pending best start with
    | none =>
        ∀ j, ∀ hj : j < pending.length, ¬deliverableB entries pending[j]
    | some chosen =>
        ∃ hchosen : chosen < pending.length,
          deliverableB entries pending[chosen] ∧
          (∀ j, ∀ hj : j < pending.length,
            deliverableB entries pending[j] →
            pending[chosen].stamp.val ≤ pending[j].stamp.val) ∧
          (∀ j, j < chosen → ∀ hj : j < pending.length,
            deliverableB entries pending[j] →
            pending[chosen].stamp.val < pending[j].stamp.val) := by
  intro start
  induction hrec : pending.length - start using Nat.strong_induction_on
    generalizing start with
  | _ fuel ih =>
  intro best invariant
  rcases invariant with ⟨hbest, hnone⟩
  by_cases hstart : start < pending.length
  · have hfuel : pending.length - (start + 1) < fuel := by omega
    unfold chooseFrom
    simp only [hstart, dif_pos]
    apply ih _ hfuel _ rfl
    constructor
    · intro current hcurrent
      by_cases hdel : deliverableB entries pending[start]
      · simp only [hdel, if_pos] at hcurrent
        match hbestShape : best with
        | none =>
            simp at hcurrent
            subst hcurrent
            refine ⟨by omega, hstart, hdel, ?_, ?_⟩
            · intro j hj hjlen hjdel
              by_cases hjstart : j < start
              · exact absurd hjdel (hnone rfl j hjstart hjlen)
              · have : j = start := by omega
                subst this
                exact Nat.le_refl _
            · intro j hj hjlen hjdel
              exact absurd hjdel (hnone rfl j hj hjlen)
        | some previous =>
            obtain ⟨hprev, hprevLen, hprevDel, hprevMin, hprevFirst⟩ :=
              hbest previous (by simp)
            simp only [] at hcurrent
            by_cases hkeep :
                pending[previous]!.stamp.val ≤ pending[start].stamp.val
            · simp only [hkeep, if_pos, Option.mem_def,
                Option.some.injEq] at hcurrent
              subst hcurrent
              have hprevBang : pending[previous]! = pending[previous] :=
                getElem!_pos pending previous hprevLen
              rw [hprevBang] at hkeep
              refine ⟨by omega, hprevLen, hprevDel, ?_, hprevFirst⟩
              intro j hj hjlen hjdel
              by_cases hjstart : j < start
              · exact hprevMin j hjstart hjlen hjdel
              · have : j = start := by omega
                subst this
                exact hkeep
            · simp only [hkeep, if_false, Option.mem_def,
                Option.some.injEq] at hcurrent
              subst hcurrent
              have hprevBang : pending[previous]! = pending[previous] :=
                getElem!_pos pending previous hprevLen
              rw [hprevBang] at hkeep
              rw [Nat.not_le] at hkeep
              refine ⟨by omega, hstart, hdel, ?_, ?_⟩
              · intro j hj hjlen hjdel
                by_cases hjstart : j < start
                · have := hprevMin j hjstart hjlen hjdel
                  omega
                · have : j = start := by omega
                  subst this
                  exact Nat.le_refl _
              · intro j hj hjlen hjdel
                have := hprevMin j hj hjlen hjdel
                omega
      · simp only [hdel] at hcurrent
        obtain ⟨hprev, hprevLen, hprevDel, hprevMin, hprevFirst⟩ :=
          hbest current hcurrent
        refine ⟨by omega, hprevLen, hprevDel, ?_, hprevFirst⟩
        intro j hj hjlen hjdel
        by_cases hjstart : j < start
        · exact hprevMin j hjstart hjlen hjdel
        · have : j = start := by omega
          subst this
          exact absurd hjdel hdel
    · intro hshape j hj hjlen
      by_cases hdel : deliverableB entries pending[start]
      · exfalso
        by_cases hbestShape : best = none
        · simp [hbestShape, hdel] at hshape
        · obtain ⟨previous, hprev⟩ := Option.ne_none_iff_exists'.mp hbestShape
          simp [hprev, hdel] at hshape
          split at hshape <;> simp_all
      · simp only [hdel] at hshape
        by_cases hjstart : j < start
        · exact hnone hshape j hjstart hjlen
        · have : j = start := by omega
          subst this
          exact hdel
  · unfold chooseFrom
    simp only [hstart]
    match hbestShape : best with
    | none =>
        intro j hjlen
        exact hnone rfl j (by omega) hjlen
    | some chosen =>
        obtain ⟨_, hlen, hdel, hmin, hfirst⟩ :=
          hbest chosen (by simp)
        exact ⟨hlen, hdel, fun j hjlen => hmin j (by omega) hjlen, hfirst⟩

/-- Quiescence: the chooser returns nothing exactly when no pending event
    is deliverable. -/
theorem choose_none_iff (entries : List (Key × Value)) (pending : List Ev) :
    choose entries pending = none ↔
      ∀ j, ∀ hj : j < pending.length,
        ¬deliverableB entries pending[j] := by
  constructor
  · intro hnone
    have := chooseFrom_correct entries pending 0 none ⟨by simp, by simp⟩
    rw [choose] at hnone
    rw [hnone] at this
    exact this
  · intro hquiet
    by_contra hsome
    obtain ⟨chosen, hchosen⟩ := Option.ne_none_iff_exists'.mp hsome
    have := chooseFrom_correct entries pending 0 none ⟨by simp, by simp⟩
    rw [choose] at hchosen
    rw [hchosen] at this
    obtain ⟨hlen, hdel, _, _⟩ := this
    exact hquiet chosen hlen hdel

/-- The chosen index is in bounds, deliverable, stamp-minimal among the
    deliverable, and first among stamp ties. -/
theorem choose_spec (entries : List (Key × Value)) (pending : List Ev)
    (chosen : Nat) (hchoice : choose entries pending = some chosen) :
    ∃ hchosen : chosen < pending.length,
      deliverableB entries pending[chosen] ∧
      (∀ j, ∀ hj : j < pending.length,
        deliverableB entries pending[j] →
        pending[chosen].stamp.val ≤ pending[j].stamp.val) ∧
      (∀ j, j < chosen → ∀ hj : j < pending.length,
        deliverableB entries pending[j] →
        pending[chosen].stamp.val < pending[j].stamp.val) := by
  have := chooseFrom_correct entries pending 0 none ⟨by simp, by simp⟩
  rw [choose] at hchoice
  rw [hchoice] at this
  exact this

/-! ## The removal observation -/

/-- Pure spelling of `Vec::swap_remove`: the removed slot takes the final
    element, and the length drops by one. -/
def swapRemovePure (pending : List Ev) (index : Nat) : List Ev :=
  if h : pending = [] then []
  else (pending.set index (pending.getLast h)).dropLast

private theorem swap_remove_eq (v : alloc.vec.Vec Ev) (index : Std.Usize)
    (hindex : index.val < v.val.length) :
    ∃ pending,
      alloc.vec.Vec.swap_remove Global v index =
        ok (v.val[index.val], pending) ∧
      pending.val = swapRemovePure v.val index.val := by
  have hne : v.val ≠ [] := by
    intro hempty
    simp [hempty] at hindex
  unfold alloc.vec.Vec.swap_remove
  have hcond : index.val < v.length := by simpa using hindex
  simp only [hcond, dif_pos]
  refine ⟨_, rfl, ?_⟩
  rw [swapRemovePure, dif_neg hne]

/-- Removal is exact: the removed occurrence beside the survivors is a
    permutation of the original buffer, so exactly that occurrence left. -/
theorem swap_remove_perm (pending : List Ev) (index : Nat)
    (hindex : index < pending.length) :
    (pending[index] :: swapRemovePure pending index).Perm pending := by
  have hne : pending ≠ [] := by
    intro hempty
    simp [hempty] at hindex
  rw [swapRemovePure, dif_neg hne]
  set g := pending.getLast hne with hg
  have hsplit : pending.dropLast ++ [g] = pending :=
    List.dropLast_append_getLast hne
  set D := pending.dropLast with hD
  have hlen : pending.length = D.length + 1 := by
    rw [← hsplit]; simp
  by_cases hedge : index < D.length
  · -- The removed slot is interior: the final element moves into it.
    have hset : pending.set index g = D.set index g ++ [g] := by
      rw [← hsplit, List.set_append]
      simp [hedge]
    have hdrop : (pending.set index g).dropLast = D.set index g := by
      rw [hset]
      exact List.dropLast_concat
    rw [hdrop]
    have hgetElem : pending[index] = D[index] := by
      simp [hD]
    rw [hgetElem]
    have hDdecomp : D = D.take index ++ D[index] :: D.drop (index + 1) := by
      conv_lhs => rw [← List.take_append_drop index D]
      rw [List.drop_eq_getElem_cons hedge]
    set T := D.take index with hTdef
    set R := D.drop (index + 1) with hRdef
    have hT : T.length = index := by
      simp [hTdef, Nat.min_eq_left (Nat.le_of_lt hedge)]
    have hsetDecomp : D.set index g = T ++ g :: R := by
      conv_lhs => rw [hDdecomp]
      rw [List.set_append]
      simp [hT]
    have hA : (D[index] :: D.set index g).Perm
        (D[index] :: g :: (T ++ R)) := by
      rw [hsetDecomp]
      exact List.Perm.cons _ List.perm_middle
    have hB : ((T ++ D[index] :: R) ++ [g]).Perm
        (D[index] :: g :: (T ++ R)) := by
      have flat : (T ++ D[index] :: R) ++ [g] =
          T ++ D[index] :: (R ++ [g]) := by simp
      rw [flat]
      refine List.perm_middle.trans (List.Perm.cons _ ?_)
      refine (List.Perm.append_left T ?_).trans List.perm_middle
      exact (List.perm_middle (a := g) (l₁ := R) (l₂ := [])).trans (by simp)
    have target : pending = (T ++ D[index] :: R) ++ [g] := by
      conv_lhs => rw [← hsplit]
      rw [← hDdecomp]
    rw [target]
    exact hA.trans hB.symm
  · -- The removed slot is the final element itself.
    have hgetElem : pending[index] = g := by
      rw [hg, List.getLast_eq_getElem]
      congr 1
      omega
    have hset : pending.set index g = pending := by
      rw [← hgetElem, List.set_getElem_self]
    rw [hset, hgetElem, ← hD]
    have : (g :: D).Perm (D ++ [g]) := by
      simpa using (List.perm_middle (a := g) (l₁ := D) (l₂ := [])).symm
    rw [← hsplit]
    exact this

/-! ## The generated loop refines the canonical chooser -/

private theorem chooseFrom_step (entries : List (Key × Value))
    (pending : List Ev) (best : Option Nat) (start : Nat)
    (hstart : start < pending.length) :
    chooseFrom entries pending best start =
      chooseFrom entries pending
        (if deliverableB entries pending[start] then
          match best with
          | none => some start
          | some current =>
              if pending[current]!.stamp.val ≤ pending[start].stamp.val then
                some current
              else some start
        else best)
        (start + 1) := by
  conv_lhs => rw [chooseFrom]
  simp [hstart]

private theorem chooseFrom_exhausted (entries : List (Key × Value))
    (pending : List Ev) (best : Option Nat) (start : Nat)
    (hstart : ¬start < pending.length) :
    chooseFrom entries pending best start = best := by
  rw [chooseFrom]
  simp [hstart]

private def ChooserBodyPost (entries : List (Key × Value))
    (v : alloc.vec.Vec Ev) (target : Option Nat) :
    ControlFlow (core.ops.range.Range Std.Usize × Option Std.Usize)
      (Option Std.Usize) → Prop
  | .cont (iter, best) =>
      iter.«end» = v.len ∧ iter.start.val ≤ v.val.length ∧
      (∀ current ∈ best, current.val < v.val.length) ∧
      chooseFrom entries v.val (best.map (·.val)) iter.start.val = target
  | .done chosen => chosen.map (·.val) = target

private theorem chooser_body_spec (progress : Vector) (v : alloc.vec.Vec Ev)
    (iter : core.ops.range.Range Std.Usize) (best : Option Std.Usize)
    (hend : iter.«end» = v.len) (_hle : iter.start.val ≤ v.val.length)
    (hbest : ∀ current ∈ best, current.val < v.val.length) :
    metis.ideal.Ideal.next_deliverable_loop.body fifo progress v iter best
      ⦃ result =>
        ChooserBodyPost progress.counters.entries v
          (chooseFrom progress.counters.entries v.val (best.map (·.val))
            iter.start.val) result ∧
        match result with
        | .cont (iter', _) =>
            iter'.«end».val - iter'.start.val <
              iter.«end».val - iter.start.val
        | .done _ => True ⦄ := by
  unfold metis.ideal.Ideal.next_deliverable_loop.body
  step
  by_cases hmore : iter.start.val < iter.«end».val
  · simp only [hmore, if_pos] at o_post1
    obtain ⟨ho, hstep⟩ := o_post1
    have hendval : iter1.«end».val = iter.«end».val := by rw [o_post2]
    have hidx : iter.start.val < v.val.length := by
      rw [hend] at hmore
      simpa using hmore
    simp only [ho]
    step
    simp only [event_post]
    rw [is_deliverable_eq]
    simp only [bind_tc_ok]
    cases hdel : deliverableB progress.counters.entries
        v.val[iter.start.val] with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        simp only [WP.spec_ok, ChooserBodyPost]
        refine ⟨⟨o_post2.trans hend, by omega, hbest, ?_⟩, by omega⟩
        rw [chooseFrom_step _ _ _ _ hidx]
        simp [hdel, hstep]
    | true =>
        simp only [reduceIte]
        cases best with
        | none =>
            simp only [WP.spec_ok, ChooserBodyPost]
            refine ⟨⟨o_post2.trans hend, by omega, ?_, ?_⟩, by omega⟩
            · intro current hcurrent
              simp at hcurrent
              exact hcurrent ▸ hidx
            · rw [chooseFrom_step _ _ _ _ hidx]
              simp [hdel, hstep]
        | some current =>
            have hcur : current.val < v.val.length :=
              hbest current (by simp)
            simp only []
            step
            simp only [e_post]
            rw [le_eq]
            simp only [bind_tc_ok]
            by_cases hkeep : v.val[current.val].stamp.val ≤
                v.val[iter.start.val].stamp.val
            · simp only [hkeep, decide_true, reduceIte]
              simp only [WP.spec_ok, ChooserBodyPost]
              refine ⟨⟨o_post2.trans hend, by omega, ?_, ?_⟩, by omega⟩
              · intro c hc
                simp at hc
                exact hc ▸ hcur
              · rw [chooseFrom_step _ _ _ _ hidx]
                have hbang : v.val[current.val]! = v.val[current.val] :=
                  getElem!_pos v.val current.val hcur
                simp [hdel, hbang, hkeep, hstep]
            · simp only [hkeep, decide_false, Bool.false_eq_true, if_false,
                ]
              simp only [WP.spec_ok, ChooserBodyPost]
              refine ⟨⟨o_post2.trans hend, by omega, ?_, ?_⟩, by omega⟩
              · intro c hc
                simp at hc
                exact hc ▸ hidx
              · rw [chooseFrom_step _ _ _ _ hidx]
                have hbang : v.val[current.val]! = v.val[current.val] :=
                  getElem!_pos v.val current.val hcur
                simp [hdel, hbang, hkeep, hstep]
  · simp only [hmore, if_false] at o_post1
    obtain ⟨ho, _⟩ := o_post1
    simp only [ho]
    simp only [WP.spec_ok, ChooserBodyPost]
    refine ⟨?_, trivial⟩
    rw [chooseFrom_exhausted]
    rw [hend] at hmore
    simpa using hmore

private theorem chooser_loop_spec (progress : Vector) (v : alloc.vec.Vec Ev)
    (start : Std.Usize) (best : Option Std.Usize)
    (hstart : start.val ≤ v.val.length)
    (hbest : ∀ current ∈ best, current.val < v.val.length) :
    metis.ideal.Ideal.next_deliverable_loop fifo
        { start := start, «end» := v.len } progress v best
      ⦃ chosen => chosen.map (·.val) =
          chooseFrom progress.counters.entries v.val
            (best.map (·.val)) start.val ⦄ := by
  unfold metis.ideal.Ideal.next_deliverable_loop
  apply loop.spec_decr_nat
    (measure := fun (state :
      core.ops.range.Range Std.Usize × Option Std.Usize) =>
      state.1.«end».val - state.1.start.val)
    (inv := fun state =>
      state.1.«end» = v.len ∧ state.1.start.val ≤ v.val.length ∧
      (∀ current ∈ state.2, current.val < v.val.length) ∧
      chooseFrom progress.counters.entries v.val
          (state.2.map (·.val)) state.1.start.val =
        chooseFrom progress.counters.entries v.val
          (best.map (·.val)) start.val)
  · rintro ⟨iter, running⟩ ⟨hend, hle, hrun, hanswer⟩
    simp only []
    apply WP.spec_mono
      (chooser_body_spec progress v iter running hend hle hrun)
    rintro (⟨iter', best'⟩ | chosen) ⟨hpost, hmeasure⟩
    · simp only [ChooserBodyPost] at hpost
      obtain ⟨hend', hle', hrun', hstep⟩ := hpost
      exact ⟨⟨hend', hle', hrun', hstep.trans hanswer⟩, hmeasure⟩
    · simp only [ChooserBodyPost] at hpost
      exact hpost.trans hanswer
  · exact ⟨rfl, hstart, hbest, rfl⟩


private theorem next_deliverable_spec (progress : Vector)
    (v : alloc.vec.Vec Ev) :
    metis.ideal.Ideal.next_deliverable fifo ⟨progress, v⟩
      ⦃ chosen => chosen.map (·.val) =
          choose progress.counters.entries v.val ⦄ := by
  unfold metis.ideal.Ideal.next_deliverable
  simp only []
  have spec := chooser_loop_spec progress v 0#usize none
    (by simp) (by simp)
  apply WP.spec_mono spec
  intro chosen hchosen
  simpa [choose] using hchosen

/-! ## The one-step release contract -/

/-- The one-step release of the shipped `pop_ready_event` at
    `Ideal<u64, Fifo>`, through the owned extraction root. On every input
    the root normal-returns. Quiescence is exact: the machine is unchanged
    and no witness is minted exactly when no pending occurrence is
    deliverable. Otherwise the first stamp-minimal deliverable occurrence
    is removed by the swap-remove transition, progress advances by the one
    FIFO transition for exactly that occurrence, and the returned witness
    carries it. -/
private def ReleasePost (progress : Vector) (v : alloc.vec.Vec Ev)
    (result : (Option Witness) × State) : Prop :=
  match choose progress.counters.entries v.val with
  | none => result = (none, ⟨progress, v⟩)
  | some chosen =>
      ∃ hchosen : chosen < v.val.length,
        result.2.progress.counters.entries =
          Fifo.advancePure (stationOf v.val[chosen].stamp)
            v.val[chosen].deps progress.counters.entries ∧
        result.2.pending.val = swapRemovePure v.val chosen ∧
        result.1 = some ⟨v.val[chosen], ()⟩

private theorem pop_ready_event_spec (progress : Vector)
    (v : alloc.vec.Vec Ev) :
    metis.ideal.Ideal.pop_ready_event fifo ⟨progress, v⟩
      ⦃ result => ReleasePost progress v result ⦄ := by
  unfold metis.ideal.Ideal.pop_ready_event
  apply WP.spec_bind (next_deliverable_spec progress v)
  intro chosen hchosen
  cases chosen with
  | none =>
      unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
      simp only [bind_tc_ok]
      unfold
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      simp only [bind_tc_ok, WP.spec_ok]
      simp only [Option.map_none] at hchosen
      unfold ReleasePost
      rw [← hchosen]
  | some index =>
      simp only [Option.map_some] at hchosen
      obtain ⟨hlen, _, _, _⟩ :=
        choose_spec progress.counters.entries v.val index.val hchosen.symm
      unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch
      simp only [bind_tc_ok]
      unfold metis.ideal.Ideal.release_index
      obtain ⟨pending', hswap, hpending⟩ := swap_remove_eq v index hlen
      rw [hswap]
      simp only [bind_tc_ok]
      change (do
        let (r, self1) ←
          (do
            let i ← kairos.stamp.Kairos.station_id v.val[index.val].stamp
            let t ←
              metis.gate.fifo.Fifo.Insts.MinervaMetisGateGateU64VersionVector.advance
                progress i v.val[index.val].deps
            let r ← metis.ideal.released.Released.new fifo v.val[index.val]
            ok (r, ({ progress := t, pending := pending' } : State)))
        ok (some r, self1)) ⦃ result => ReleasePost progress v result ⦄
      rw [show kairos.stamp.Kairos.station_id v.val[index.val].stamp =
        ok (stationOf v.val[index.val].stamp) from station_id_eq _]
      simp only [bind_tc_ok]
      rw [advance_eq]
      simp only [bind_tc_ok]
      unfold metis.ideal.released.Released.new
      simp only [bind_tc_ok]
      unfold ReleasePost
      rw [← hchosen]
      exact ⟨hlen, rfl, hpending, rfl⟩

/-- The one-step release of the shipped `pop_ready_event` at
    `Ideal<u64, Fifo>`, through the owned extraction root. On every input
    the root normal-returns. Quiescence is exact: the machine is unchanged
    and no witness is minted exactly when no pending occurrence is
    deliverable. Otherwise the first stamp-minimal deliverable occurrence
    is removed by the swap-remove transition, progress advances by the one
    FIFO transition for exactly that occurrence, and the returned witness
    carries it. -/
theorem release_step (state : State) :
    metis.ideal.ideal_pop_ready_event_extraction_root state
      ⦃ result =>
        match choose state.progress.counters.entries state.pending.val with
        | none => result = (state, none)
        | some chosen =>
            ∃ hchosen : chosen < state.pending.val.length,
              result.1.progress.counters.entries =
                Fifo.advancePure (stationOf state.pending.val[chosen].stamp)
                  state.pending.val[chosen].deps
                  state.progress.counters.entries ∧
              result.1.pending.val =
                swapRemovePure state.pending.val chosen ∧
              result.2 = some ⟨state.pending.val[chosen], ()⟩ ⦄ := by
  obtain ⟨progress, v⟩ := state
  unfold metis.ideal.ideal_pop_ready_event_extraction_root
  apply WP.spec_bind (pop_ready_event_spec progress v)
  rintro ⟨released, machine⟩ hpost
  simp only []
  unfold ReleasePost at hpost
  split
  · rename_i hnone
    have hnone' : choose progress.counters.entries v.val = none := hnone
    rw [hnone'] at hpost
    simp only [Prod.mk.injEq] at hpost
    obtain ⟨hreleased, hmachine⟩ := hpost
    simp [WP.spec_ok, hmachine, hreleased]
  · rename_i chosen hsome
    have hsome' : choose progress.counters.entries v.val = some chosen := hsome
    rw [hsome'] at hpost
    exact hpost

/-- Release advances exactly once: a deliverable occurrence moves its own
    station's counter to the next sequence number and no other station. -/
theorem release_advances_exactly_once (entries : List (Key × Value))
    (event : Ev) (hdel : deliverableB entries event = true) (query : Key) :
    (Fifo.counter (Fifo.advancePure (stationOf event.stamp) event.deps entries)
        query).val =
      if (stationOf event.stamp).val = query.val then
        (Fifo.counter entries query).val + 1
      else (Fifo.counter entries query).val := by
  have shift := Fifo.advance_counter (stationOf event.stamp) event.deps entries query
  simp only [deliverableB, decide_eq_true_eq] at hdel
  obtain ⟨hbound, hnext⟩ := hdel
  rw [shift]
  by_cases hstation : (stationOf event.stamp).val = query.val
  · have : stationOf event.stamp = query := UScalar.eq_of_val_eq hstation
    subst this
    simp [hnext]
  · simp [hstation]

/-- The composed one-step contract: the exact quiescence reading of an
    empty return, and for a minted witness the full semantic reading of
    the release — deliverability, stamp minimality, first-tie canonicity,
    removal as a permutation, and the exactly-once counter advance. -/
theorem release_contract (state : State) :
    metis.ideal.ideal_pop_ready_event_extraction_root state
      ⦃ result =>
        (result.2 = none →
          result.1 = state ∧
          ∀ j, ∀ hj : j < state.pending.val.length,
            ¬deliverableB state.progress.counters.entries
              state.pending.val[j]) ∧
        (∀ witness, result.2 = some witness →
          ∃ chosen, ∃ hchosen : chosen < state.pending.val.length,
            witness = ⟨state.pending.val[chosen], ()⟩ ∧
            deliverableB state.progress.counters.entries
              state.pending.val[chosen] ∧
            (∀ j, ∀ hj : j < state.pending.val.length,
              deliverableB state.progress.counters.entries
                state.pending.val[j] →
              state.pending.val[chosen].stamp.val ≤
                state.pending.val[j].stamp.val) ∧
            (∀ j, j < chosen → ∀ hj : j < state.pending.val.length,
              deliverableB state.progress.counters.entries
                state.pending.val[j] →
              state.pending.val[chosen].stamp.val <
                state.pending.val[j].stamp.val) ∧
            (state.pending.val[chosen] :: result.1.pending.val).Perm
              state.pending.val ∧
            (∀ query : Key,
              (Fifo.counter result.1.progress.counters.entries query).val =
                if (stationOf state.pending.val[chosen].stamp).val =
                    query.val then
                  (Fifo.counter state.progress.counters.entries query).val + 1
                else (Fifo.counter state.progress.counters.entries query).val)) ⦄ := by
  apply WP.spec_mono (release_step state)
  intro result hpost
  cases hchoice : choose state.progress.counters.entries state.pending.val with
  | none =>
      rw [hchoice] at hpost
      constructor
      · intro _
        refine ⟨congrArg Prod.fst hpost, ?_⟩
        exact (choose_none_iff _ _).mp hchoice
      · intro witness hwitness
        rw [hpost] at hwitness
        exact absurd hwitness (by simp)
  | some chosen =>
      rw [hchoice] at hpost
      obtain ⟨hchosen, hadvance, hpending, hwitness⟩ := hpost
      obtain ⟨_, hdel, hmin, hfirst⟩ :=
        choose_spec _ _ chosen hchoice
      constructor
      · intro hnone
        rw [hnone] at hwitness
        exact absurd hwitness.symm (by simp)
      · intro witness hsome
        refine ⟨chosen, hchosen, ?_, hdel, hmin, hfirst, ?_, ?_⟩
        · rw [hwitness] at hsome
          exact (Option.some.injEq _ _ ▸ hsome).symm
        · have := swap_remove_perm state.pending.val chosen hchosen
          rw [hpending]
          exact this
        · intro query
          rw [hadvance]
          exact release_advances_exactly_once
            state.progress.counters.entries
            state.pending.val[chosen] hdel query

/-- info: 'IdealRelease.choose_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.choose_none_iff

/-- info: 'IdealRelease.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.choose_spec

/-- info: 'IdealRelease.swap_remove_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.swap_remove_perm

/-- info: 'IdealRelease.release_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.release_step

/-- info: 'IdealRelease.release_advances_exactly_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.release_advances_exactly_once

/-- info: 'IdealRelease.release_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IdealRelease.release_contract

end IdealRelease

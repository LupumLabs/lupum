/- Ordered watermark preservation for the generated stability fold. -/
import Epoch.VersionVectorPreservation
import Epoch.CollectionInvariant

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Epoch.StabilityOrder

abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev Stability := minerva.metis.stability.Stability
abbrev ReportIter :=
  alloc.collections.btree.map.Iter VersionVector.Key Vector

/-- Every retained report carries a strictly ordered sparse counter map. -/
def ReportsOrdered (stability : Stability) : Prop :=
  ∀ pair ∈ stability.reports.entries,
    VersionVector.Ordered pair.2.counters.entries

private def EntriesOrdered
    (entries : List (VersionVector.Key × Vector)) : Prop :=
  ∀ pair ∈ entries, VersionVector.Ordered pair.2.counters.entries

private def OptionOrdered : Option Vector → Prop
  | none => True
  | some vector => VersionVector.Ordered vector.counters.entries

private theorem watermark_body_nil
    (abandoned : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (watermark : Option Vector) :
    minerva.metis.stability.Stability.watermark_loop.body abandoned
        { remaining := [] } watermark = ok (.done watermark) := by
  simp [minerva.metis.stability.Stability.watermark_loop.body,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

private theorem watermark_body_skip
    (abandoned : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (station : VersionVector.Key) (cut : Vector)
    (rest : List (VersionVector.Key × Vector)) (watermark : Option Vector)
    (contained : CollectionInvariant.containsU32 station abandoned.entries = true) :
    minerva.metis.stability.Stability.watermark_loop.body abandoned
        { remaining := (station, cut) :: rest } watermark =
      ok (.cont ((⟨rest⟩ : ReportIter), watermark)) := by
  unfold minerva.metis.stability.Stability.watermark_loop.body
  change (do
    let contained ←
      alloc.collections.btree.set.BTreeSet.contains
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
        core.cmp.OrdU32 core.cmp.OrdU32 abandoned station
    if contained then ok (cont ((⟨rest⟩ : ReportIter), watermark))
    else
      match watermark with
      | none => do
          let result ←
            minerva.metis.version_vector.VersionVector.Insts.CoreCloneClone.clone
              cut
          ok (cont ((⟨rest⟩ : ReportIter), some result))
      | some current => do
          let result ←
            minerva.metis.version_vector.lattice.VersionVector.meet current cut
          ok (cont ((⟨rest⟩ : ReportIter), some result))) =
    ok (cont ((⟨rest⟩ : ReportIter), watermark))
  rw [CollectionInvariant.set_contains_u32_eq]
  simp [contained]

private theorem watermark_body_seed
    (abandoned : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (station : VersionVector.Key) (cut : Vector)
    (rest : List (VersionVector.Key × Vector))
    (absent : CollectionInvariant.containsU32 station abandoned.entries = false) :
    minerva.metis.stability.Stability.watermark_loop.body abandoned
        { remaining := (station, cut) :: rest } none =
      ok (.cont ((⟨rest⟩ : ReportIter), some cut)) := by
  unfold minerva.metis.stability.Stability.watermark_loop.body
  change (do
    let contained ←
      alloc.collections.btree.set.BTreeSet.contains
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
        core.cmp.OrdU32 core.cmp.OrdU32 abandoned station
    if contained then ok (cont ((⟨rest⟩ : ReportIter), none))
    else do
      let result ←
        minerva.metis.version_vector.VersionVector.Insts.CoreCloneClone.clone cut
      ok (cont ((⟨rest⟩ : ReportIter), some result))) =
    ok (cont ((⟨rest⟩ : ReportIter), some cut))
  rw [CollectionInvariant.set_contains_u32_eq]
  simp [absent,
    minerva.metis.version_vector.VersionVector.Insts.CoreCloneClone.clone,
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone]

private theorem watermark_body_meet
    (abandoned : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (station : VersionVector.Key) (cut current : Vector)
    (rest : List (VersionVector.Key × Vector))
    (absent : CollectionInvariant.containsU32 station abandoned.entries = false) :
    minerva.metis.stability.Stability.watermark_loop.body abandoned
        { remaining := (station, cut) :: rest } (some current)
      ⦃ flow => ∃ result,
        flow = .cont ((⟨rest⟩ : ReportIter), some result) ∧
        VersionVector.Ordered result.counters.entries ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_loop.body
  change (do
    let contained ←
      alloc.collections.btree.set.BTreeSet.contains
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
        core.cmp.OrdU32 core.cmp.OrdU32 abandoned station
    if contained then ok (cont ((⟨rest⟩ : ReportIter), some current))
    else do
      let result ←
        minerva.metis.version_vector.lattice.VersionVector.meet current cut
      ok (cont ((⟨rest⟩ : ReportIter), some result)))
    ⦃ flow => ∃ result : Vector,
      flow = cont ((⟨rest⟩ : ReportIter), some result) ∧
      VersionVector.Ordered result.counters.entries ⦄
  rw [CollectionInvariant.set_contains_u32_eq]
  simp only [bind_tc_ok, absent, Bool.false_eq_true, ↓reduceIte]
  step with Epoch.VersionVectorPreservation.meet_ordered
  exact ⟨result, rfl, result_post⟩

private theorem watermark_loop_ordered
    (iter : alloc.collections.btree.map.Iter VersionVector.Key Vector)
    (abandoned : alloc.collections.btree.set.BTreeSet VersionVector.Key Global)
    (watermark : Option Vector)
    (reportsOrdered : EntriesOrdered iter.remaining)
    (watermarkOrdered : OptionOrdered watermark) :
    minerva.metis.stability.Stability.watermark_loop
        iter abandoned watermark
      ⦃ result => OptionOrdered result ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_loop
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.map.Iter
        VersionVector.Key Vector × Option Vector) =>
      state.1.remaining.length)
    (inv := fun state =>
      EntriesOrdered state.1.remaining ∧ OptionOrdered state.2)
    (post := OptionOrdered)
    (body := fun state =>
      minerva.metis.stability.Stability.watermark_loop.body
        abandoned state.1 state.2)
    (x := (iter, watermark))
  · intro state invariant
    rcases state with ⟨nextIter, held⟩
    rcases nextIter with ⟨schedule⟩
    rcases invariant with ⟨remainingOrdered, heldOrdered⟩
    cases schedule with
    | nil =>
        rw [watermark_body_nil]
        exact heldOrdered
    | cons pair rest =>
        rcases pair with ⟨station, cut⟩
        have cutOrdered := remainingOrdered (station, cut)
          (List.mem_cons_self ..)
        have restOrdered : EntriesOrdered rest := by
          intro pair membership
          exact remainingOrdered pair (List.mem_cons_of_mem _ membership)
        cases contained : CollectionInvariant.containsU32 station abandoned.entries with
        | false =>
            cases held with
            | none =>
                rw [watermark_body_seed abandoned station cut rest contained]
                exact ⟨⟨restOrdered, cutOrdered⟩, by simp⟩
            | some current =>
                apply WP.spec_mono
                  (watermark_body_meet abandoned station cut current rest contained)
                intro flow flowExact
                rcases flowExact with ⟨result, rfl, resultOrdered⟩
                exact ⟨⟨restOrdered, resultOrdered⟩, by simp⟩
        | true =>
            rw [watermark_body_skip abandoned station cut rest held contained]
            exact ⟨⟨restOrdered, heldOrdered⟩, by simp⟩
  · exact ⟨reportsOrdered, watermarkOrdered⟩

/-- The generated stability meet returns an ordered sparse counter map. -/
theorem watermark_ordered (stability : Stability)
    (reportsOrdered : ReportsOrdered stability) :
    minerva.metis.stability.Stability.watermark stability
      ⦃ result => VersionVector.Ordered result.counters.entries ⦄ := by
  unfold minerva.metis.stability.Stability.watermark
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with (watermark_loop_ordered
    { remaining := stability.reports.entries } stability.abandoned none
      reportsOrdered trivial)
  cases iter with
  | none =>
      simp [minerva.metis.version_vector.VersionVector.new,
        alloc.collections.btree.map.BTreeMapKVGlobal.new,
        VersionVector.Ordered]
  | some watermark => exact iter_post

abbrev ReportKeys :=
  alloc.collections.btree.map.Keys VersionVector.Key Vector

private theorem watermark_cut_body_nil (stability : Stability)
    (reportsOrdered : ReportsOrdered stability) :
    minerva.metis.stability.Stability.watermark_cut_loop.body
        stability.reports stability.abandoned stability.resurgent
        stability.attested stability.unwitnessed
        ({ remaining := [] } : ReportKeys)
      ⦃ flow =>
        match flow with
        | .done result => OptionOrdered result
        | .cont _ => False ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_cut_loop.body
  simp only [
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next,
    bind_tc_ok]
  obtain ⟨watermark, call, ordered⟩ :=
    WP.spec_imp_exists (watermark_ordered stability reportsOrdered)
  rw [call]
  simpa [minerva.metis.attest.sources.Cut.from_witnessed, OptionOrdered] using
    ordered

private theorem watermark_cut_body_cons (stability : Stability)
    (station : VersionVector.Key) (rest : List VersionVector.Key) :
    minerva.metis.stability.Stability.watermark_cut_loop.body
        stability.reports stability.abandoned stability.resurgent
        stability.attested stability.unwitnessed
        ({ remaining := station :: rest } : ReportKeys)
      ⦃ flow =>
        match flow with
        | .done result => OptionOrdered result
        | .cont next => next.remaining = rest ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_cut_loop.body
  change (do
    let abandoned ←
      alloc.collections.btree.set.BTreeSet.contains
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
        core.cmp.OrdU32 core.cmp.OrdU32 stability.abandoned station
    if abandoned then ok (cont (⟨rest⟩ : ReportKeys))
    else do
      let unwitnessed ←
        alloc.collections.btree.set.BTreeSet.contains
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
          core.cmp.OrdU32 core.cmp.OrdU32 stability.unwitnessed station
      if unwitnessed then ok (done none)
      else ok (cont (⟨rest⟩ : ReportKeys)))
    ⦃ flow =>
      match flow with
      | .done result => OptionOrdered result
      | .cont next => next.remaining = rest ⦄
  rw [CollectionInvariant.set_contains_u32_eq]
  simp only [bind_tc_ok]
  cases abandoned : CollectionInvariant.containsU32 station stability.abandoned.entries with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [CollectionInvariant.set_contains_u32_eq]
      simp only [bind_tc_ok]
      cases unwitnessed : CollectionInvariant.containsU32 station stability.unwitnessed.entries <;>
        simp [OptionOrdered]
  | true => simp

private theorem watermark_cut_loop_ordered (stability : Stability)
    (reportsOrdered : ReportsOrdered stability) (iter : ReportKeys) :
    minerva.metis.stability.Stability.watermark_cut_loop iter
        stability.reports stability.abandoned stability.resurgent
        stability.attested stability.unwitnessed
      ⦃ result => OptionOrdered result ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_cut_loop
  apply loop.spec_decr_nat
    (measure := fun (state : ReportKeys) => state.remaining.length)
    (inv := fun _ => True)
    (post := OptionOrdered)
    (body := fun state =>
      minerva.metis.stability.Stability.watermark_cut_loop.body
        stability.reports stability.abandoned stability.resurgent
        stability.attested stability.unwitnessed state)
    (x := iter)
  · intro state _
    cases scheduleEq : state.remaining with
    | nil =>
        have stateEq : state = ({ remaining := [] } : ReportKeys) := by
          cases state
          simp_all
        subst state
        apply WP.spec_mono (watermark_cut_body_nil stability reportsOrdered)
        intro flow flowExact
        cases flow with
        | done result => exact flowExact
        | cont next => exact False.elim flowExact
    | cons station rest =>
        have stateEq : state = ({ remaining := station :: rest } : ReportKeys) := by
          cases state
          simp_all
        subst state
        apply WP.spec_mono (watermark_cut_body_cons stability station rest)
        intro flow flowExact
        cases flow with
        | done result => exact flowExact
        | cont next =>
            simp only at flowExact
            exact ⟨trivial, by simp [flowExact]⟩
  · trivial

/-- The witnessed watermark path preserves report order or refuses with `none`. -/
theorem watermark_cut_ordered (stability : Stability)
    (reportsOrdered : ReportsOrdered stability) :
    minerva.metis.stability.Stability.watermark_cut stability
      ⦃ result => ∀ watermark, result = some watermark →
        VersionVector.Ordered watermark.counters.entries ⦄ := by
  unfold minerva.metis.stability.Stability.watermark_cut
    alloc.collections.btree.map.BTreeMap.keys
  apply WP.spec_mono
    (watermark_cut_loop_ordered stability reportsOrdered
      { remaining := stability.reports.entries.map Prod.fst })
  intro result resultOrdered watermark resultEq
  cases result with
  | none => simp at resultEq
  | some held =>
      simp only [Option.some.injEq] at resultEq
      subst held
      exact resultOrdered

/-! ## Axiom footprint -/

/-- info: 'Epoch.StabilityOrder.watermark_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms watermark_ordered

/-- info: 'Epoch.StabilityOrder.watermark_cut_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms watermark_cut_ordered

end Epoch.StabilityOrder

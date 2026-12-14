import Minerva.Order.PosetRecognitionQueries
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Cover certificates for poset recognition: forcing, failure, and two recognizers

The question. `PosetRecognitionQueries` decides from gate queries whether the reachable
family of a monotone gate is closed under intersection with at most `4 n²` queries, and proves
`⌊n / 2⌋ (⌈n / 2⌉ - 1)` queries necessary. Packet gives a short certificate that forces
the family of a given poset, a recognizer built on it with at most `n² + n + ⌊n² / 4⌋`
queries, and a certificate of failure with at most `n + 2` answers. This module mechanizes
these arguments.

What the module owns:

* the cover certificate: for a strict partial order on a finset `L` of letters
  (`StrictOrderOn`), the answers `CoverCert`: the gate enables each `x ∈ L` at its strict
  predecessors (`predSet`), disables each letter outside `L` at `L`, and for each cover
  `y ⋖ x` (`Covers`, `covers`) disables `x` at `L` without the up-set of `y` (`upSet`); a
  monotone gate with these answers reaches exactly the down-sets of the order inside `L`
  (`IsDown`, `reachable_iff_isDown`), so its family is closed under intersection
  (`interClosed_of_coverCert`); a gate whose family is those down-sets gives these answers
  (`coverCert_of_reachable_iff`, `coverCert_iff`); as answered pairs (`certificate`) the
  answers are the oracle's (`coverCert_iff_certificate`), there are at most `card α` plus the
  number of covers of them (`card_certificate_le`), and every monotone gate that agrees with
  such a gate at them has the same family (`reachable_iff_of_agree`);
* the cover bound: the cover graph is triangle-free (`coverGraph_cliqueFree`), so a strict
  partial order on `m` letters has at most `⌊m² / 4⌋` covers (`card_covers_le`), by
  Turán's theorem for `r = 2` in Mathlib (`SimpleGraph.CliqueFree.card_edgeFinset_le`);
* the recognizer `coverRecognize`: DISCOVER (`discover`, by restart scans `scan`) returns a
  legal word of the live letters, and its last scan the negative answers of the other letters
  (`discover_eq_sat`); CANDIDATE (`avoid`) runs, for each letter `e` of the word, one pass
  over the suffix after `e` from the prefix before it, and reads the candidate `cand`:
  `e < d` when `e ≠ d` and the pass misses `d`; a candidate that is not a strict order is
  rejected; VERIFY (`verify`) asks the positive and the cover queries of the certificate;
  `coverRecognize_decides`: the test is exact; `cost_coverRecognize_le`: at most
  `n² + n + ⌊n² / 4⌋` queries for a list of `n` distinct letters; `exists_cover_recognizer`:
  the statement on `Fin n`;
* the recognizer `peelRecognize`: SWEEP (`sweeps`) runs greedy passes over all the letters
  until one executes nothing, and tags each letter with the number of its pass; a letter of
  pass `σ ≥ 2` is disabled at the letters of the passes up to `σ - 2` (`sweeps_spec`); PEEL
  (`peel`, `peelOne`) finds the strict predecessors of each letter of the word: starting
  from the letters before it, each kept letter that lies below no kept letter is tested by
  asking the letter at the kept set without it, and dropped on a positive answer
  (`peelOne_spec`); the kept sets form the candidate `below`, verified as before;
  `peelRecognize_decides`: the test is exact; `cost_peelRecognize_le`: at most
  `n (n + 5) / 2 + ⌊n² / 4⌋` queries for a list of `n` distinct letters;
  `exists_peel_recognizer`: the statement on `Fin n`;
* the reference gate at its certificate: for an injection `p` from the dependent to the
  free letters of `PosetRecognitionQueries.base`, the answers "free letters enabled at the
  empty set, each dependent letter `x` enabled at the free letters, and `x` disabled at
  everything but itself and one free letter other than `p x`" force an intersection-closed
  family (`interClosed_of_baseAnswers`); `baseQuery` asks them and falls back on
  `peelRecognize` (`baseQuery_decides`, `cost_baseQuery_base_le`); with at least three
  letters on each side and no more dependent than free letters, some deciding algorithm
  asks exactly `card β * (card τ + 1)` queries against `base` (`exists_decides_cost_base`),
  so `cost_ge_of_decides_sharp` is the most that this reference gives;
* the certificate of failure: when the family is not closed under intersection, at most
  `n + 2` answered pairs, true for the gate, such that no monotone gate that gives them has
  an intersection-closed family (`exists_failure_certificate`);
* the peel recognizer is certified: `knownAfter`, the positive answers after a run, gives
  the rule for sequences (`certified_bind`); certification survives more known answers
  (`certified_mono`); when the answers hold, for each letter of a word, a set `t z` of
  earlier letters at which it is enabled (`KnowsTable`), every set of letters of the word
  that contains `t z` with `z` is certified (`reachable_of_knowsTable`); the sweeps ask at
  the set of the word, each peel at a kept set without a letter below no kept letter, and
  the verification at down-sets of the candidate (`certified_sweeps`, `certified_peel`,
  `certified_verify`); so `peelRecognize` is certified against every oracle
  (`certified_peelRecognize`, `peelRecognize_certified`), and by
  `exists_cost_ge_certified` it asks at least `n (n + 1) / 2 - 4` queries against some gate
  on `n ≥ 3` letters (`exists_cost_peelRecognize_ge`);
* the decided rows: the chain gate gives its five-pair certificate; the recognizer passes
  the chain with 11 queries, fails the disjunction with 15 and the gate of `three` with 10,
  and on the adversary's pair passes the reference gate with 11 and fails the changed gate
  with 9 (`chain_certificate_row`, `chain_cover_row`, `or_cover_row`, `three_cover_row`,
  `adversary_cover_row`); the peel recognizer on the same gates (`peel_rows`), and on a
  layered order of four letters with 21 queries against the bound 22 (`peel_layered_row`).

Why the recognizer is exact. If VERIFY passes, the candidate is a strict order and the gate
gives its cover certificate, so the family is the down-sets of the candidate, whatever the
passes returned. Under intersection closure, a legal word filtered to a reachable set stays
legal, so each pass returns the saturation avoiding its letter (`pass_eq_sat`); the candidate
is then the strict needs relation, the family is its down-sets
(`reachable_iff_isDown_needs`, `strictOrderOn_needs`), and the certificate holds.

Why the count. With `m` live letters, DISCOVER asks at most `Σ_{i < m} (n - i) + (n - m)`
queries (`cost_discover_le`) and the passes at most `m (m - 1) / 2` (`cost_avoid_le`),
together `(m + 1) n - m`; VERIFY asks `m` predecessor queries and one per cover
(`cost_verify_le`), and there are at most `⌊m² / 4⌋` covers. The negative answers of the
other letters come from the last scan and are not asked again.

Why the peel recognizer is exact. Soundness is the same forcing argument. Under
intersection closure every kept set is a down-set, so asking a letter at it tests whether
its strict predecessors lie inside (`peelOne_run_eq`); a kept letter below a kept
predecessor is a predecessor, so one pass against the word order returns the strict
predecessors (`peel_run_eq`).

Why the smaller count. The three phases of `coverRecognize` are bounded apart. Here the
passes that refuse a letter and its peel are bounded together (`cost_peel_add_le`). A
letter of pass `σ` keeps a predecessor of pass at least `σ - 1`, and with it that letter's
kept set, so by induction at least `σ - 1` letters; the letters kept after a negative
answer lie below no kept letter, so they are disjoint from that kept set. Hence the
`σ - 1` refusals, the dropped letters and the negative answers number at most the letters
before it plus one. The sum over `m` live letters is `Σ_{i < m} (i + 2)` with the `m`
positive answers of the passes; the other letters are asked once per pass, at most
`(m + 1) (n - m)` times (`sweeps_spec`); verification adds `m` and the covers. The total is
largest at `m = n` (`sum_range_add_two_mono`, `sum_range_add_two`).

Non-claims. The cost counts gate queries only; set operations, membership tests and the
order test of the candidate are not counted, and no answer is cached. `coverRecognize` asks
every verification query even after one has failed. The bounds `n² + n + ⌊n² / 4⌋`,
`n (n + 5) / 2 + ⌊n² / 4⌋` and `n + 2` are upper bounds: no lower bound beyond
`PosetRecognitionQueries` is stated, and the leading constant of deterministic recognition
is not determined; with the exception bound of that module it lies between `1 / 2` and
`3 / 4`. The worst case of
`peelRecognize` has leading constant between `1 / 2` and `3 / 4`; here the lower half is the
certified bound; the hybrid bound of that module gives the same half, with a linear
deficit, for every algorithm.
`coverRecognize` and `recognize` are not proved certified. `peelRecognize`
asks its positive verification queries again although the peels or the passes have
answered them, and it is not claimed optimal among sweep and peel schedules. Its bound is
attained up to one on four letters (`peel_layered_row`); the family that attains it up to
one for every `n`, and the bound with one less, are paper statements intake.
`exists_decides_cost_base` bounds what one reference gate can force; it says nothing about
adversaries that do not fix a reference. The matching lower bound
`n + 2` for certificates of failure, the randomized bounds and the identification bounds of
packet are not mechanized. Certificate sizes count distinct answered pairs. The cost
bound is stated for a list of distinct letters that holds every letter; on `Fin n` it uses
`List.finRange n`. Nothing is stated about the other antimatroid classes of packet.

Citations. The certificate, the recognizer and the certificate of failure are the paper
arguments of packet ("A small forcing certificate for a specified poset", "Exact
worst-case NO-certificate complexity", "Deterministic recognition and identification" and
"A concrete recognizer"), mechanized here. The sufficiency proof removes a maximal letter of a
down-set and inducts on its size, in place of the report's linear extension. The cover bound uses
Mathlib's Turán theorem in place of the report's degree-sum proof of Mantel's bound. The sweep
and peel schedule and its joint count are deductions made here. The certificate of the
reference gate is the paper argument of packet ("Exact minimum certificate of the
original balanced base"), mechanized here for the upper direction. That sweep and peel is
certified is stated in packet; the proof by known tables is a deduction made here.
-/

namespace Minerva.Order.PosetRecognitionCertificates

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion
open Minerva.Order.PosetRecognition Minerva.Order.PosetRecognitionQueries
open scoped List

/-! ## Orders on a finite set of letters -/

section Order

variable {α : Type*} (L : Finset α) (lt : α → α → Prop)

/-- `lt` is a strict partial order on `L`: irreflexive and transitive there. -/
def StrictOrderOn : Prop :=
  (∀ x ∈ L, ¬lt x x) ∧ ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, lt x y → lt y z → lt x z

/-- A down-set of `lt` inside `L`. -/
def IsDown (S : Finset α) : Prop :=
  S ⊆ L ∧ ∀ x ∈ S, ∀ y ∈ L, lt y x → y ∈ S

/-- `y` is covered by `x` in `L`: `y < x` with nothing of `L` strictly between. -/
def Covers (y x : α) : Prop :=
  y ∈ L ∧ x ∈ L ∧ lt y x ∧ ∀ z ∈ L, lt y z → ¬lt z x

variable [DecidableRel lt]

instance decidableStrictOrderOn : Decidable (StrictOrderOn L lt) :=
  inferInstanceAs (Decidable ((∀ x ∈ L, ¬lt x x) ∧
    ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, lt x y → lt y z → lt x z))

/-- The strict predecessors of `x` in `L`. -/
def predSet (x : α) : Finset α := L.filter (lt · x)

variable [DecidableEq α]

instance decidableCovers : DecidableRel (Covers L lt) := fun y x =>
  inferInstanceAs (Decidable (y ∈ L ∧ x ∈ L ∧ lt y x ∧ ∀ z ∈ L, lt y z → ¬lt z x))

/-- The up-set of `y` in `L`. -/
def upSet (y : α) : Finset α := L.filter fun z => z = y ∨ lt y z

/-- The cover pairs, lower letter first. -/
def covers : Finset (α × α) := (L ×ˢ L).filter fun p => Covers L lt p.1 p.2

end Order

/-! ## The cover certificate -/

section Certificate

variable {α : Type*} [DecidableEq α] {L : Finset α} {lt : α → α → Prop} [DecidableRel lt]

omit [DecidableEq α] in
theorem mem_predSet {x y : α} : y ∈ predSet L lt x ↔ y ∈ L ∧ lt y x := Finset.mem_filter

theorem mem_upSet {y z : α} : z ∈ upSet L lt y ↔ z ∈ L ∧ (z = y ∨ lt y z) :=
  Finset.mem_filter

theorem mem_covers {p : α × α} : p ∈ covers L lt ↔ Covers L lt p.1 p.2 := by
  rw [covers, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

omit [DecidableEq α] [DecidableRel lt] in
/-- A nonempty subset of `L` has an `lt`-maximal letter. -/
theorem exists_maximal_letter (h : StrictOrderOn L lt) {M : Finset α} (hM : M ⊆ L)
    (hne : M.Nonempty) :
    ∃ y ∈ M, ∀ z ∈ M, ¬lt y z := by
  classical
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image M (fun z => (M.filter (lt · z)).card) hne
  refine ⟨y, hy, fun z hz hyz => ?_⟩
  have hsub : M.filter (lt · y) ⊂ M.filter (lt · z) := by
    refine (Finset.ssubset_iff_of_subset fun w hw => ?_).mpr ⟨y, ?_, ?_⟩
    · rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, h.2 w (hM hw.1) y (hM hy) z (hM hz) hw.2 hyz⟩
    · exact Finset.mem_filter.mpr ⟨hy, hyz⟩
    · exact fun hm => h.1 y (hM hy) (Finset.mem_filter.mp hm).2
  exact absurd (hmax z hz) (not_le.mpr (Finset.card_lt_card hsub))

omit [DecidableEq α] in
/-- A down-set that misses a strict predecessor of `x` misses a letter that `x` covers. -/
theorem exists_covers_notMem (h : StrictOrderOn L lt) {I : Finset α} (hI : IsDown L lt I)
    {x : α} (hx : x ∈ L) (hmiss : ¬predSet L lt x ⊆ I) : ∃ y, y ∉ I ∧ Covers L lt y x := by
  classical
  have hne : (predSet L lt x \ I).Nonempty := Finset.sdiff_nonempty.mpr hmiss
  obtain ⟨y, hy, hmax⟩ :=
    exists_maximal_letter h (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) hne
  obtain ⟨hyp, hyI⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨hyL, hyx⟩ := mem_predSet.mp hyp
  refine ⟨y, hyI, hyL, hx, hyx, fun z hzL hyz hzx => ?_⟩
  by_cases hzI : z ∈ I
  · exact hyI (hI.2 z hzI y hyL hyz)
  · exact hmax z (Finset.mem_sdiff.mpr ⟨mem_predSet.mpr ⟨hzL, hzx⟩, hzI⟩) hyz

/-- A down-set that misses `y` avoids the up-set of `y`. -/
theorem subset_sdiff_upSet {I : Finset α} (hI : IsDown L lt I) {y : α} (hyL : y ∈ L)
    (hy : y ∉ I) : I ⊆ L \ upSet L lt y := by
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨hI.1 hz, fun hzu => ?_⟩
  rcases (mem_upSet.mp hzu).2 with rfl | hyz
  · exact hy hz
  · exact hy (hI.2 z hz y hyL hyz)

omit [DecidableEq α] [DecidableRel lt] in
/-- `L` is a down-set. -/
theorem isDown_self : IsDown L lt L := ⟨subset_rfl, fun _ _ _ hy _ => hy⟩

omit [DecidableRel lt] in
/-- Down-sets are closed under intersection. -/
theorem IsDown.inter {S T : Finset α} (hS : IsDown L lt S) (hT : IsDown L lt T) :
    IsDown L lt (S ∩ T) :=
  ⟨Finset.inter_subset_left.trans hS.1, fun x hx y hy hyx => Finset.mem_inter.mpr
    ⟨hS.2 x (Finset.mem_inter.mp hx).1 y hy hyx, hT.2 x (Finset.mem_inter.mp hx).2 y hy hyx⟩⟩

omit [DecidableEq α] in
/-- The strict predecessors of a letter of `L` form a down-set. -/
theorem isDown_predSet (h : StrictOrderOn L lt) {x : α} (hx : x ∈ L) :
    IsDown L lt (predSet L lt x) := by
  refine ⟨Finset.filter_subset _ _, fun z hz y hy hyz => ?_⟩
  obtain ⟨hzL, hzx⟩ := mem_predSet.mp hz
  exact mem_predSet.mpr ⟨hy, h.2 y hy z hzL x hx hyz hzx⟩

/-- So do the strict predecessors with the letter. -/
theorem isDown_insert_predSet (h : StrictOrderOn L lt) {x : α} (hx : x ∈ L) :
    IsDown L lt (insert x (predSet L lt x)) := by
  refine ⟨Finset.insert_subset hx (Finset.filter_subset _ _), fun z hz y hy hyz => ?_⟩
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.mem_insert_of_mem (mem_predSet.mpr ⟨hy, hyz⟩)
  · exact Finset.mem_insert_of_mem ((isDown_predSet h hx).2 z hz y hy hyz)

/-- `L` without the up-set of a letter is a down-set. -/
theorem isDown_sdiff_upSet (h : StrictOrderOn L lt) {y : α} (hy : y ∈ L) :
    IsDown L lt (L \ upSet L lt y) := by
  refine ⟨Finset.sdiff_subset, fun z hz w hw hwz => Finset.mem_sdiff.mpr ⟨hw, fun hwu => ?_⟩⟩
  obtain ⟨hzL, hzu⟩ := Finset.mem_sdiff.mp hz
  rcases (mem_upSet.mp hwu).2 with rfl | hyw
  · exact hzu (mem_upSet.mpr ⟨hzL, .inr hwz⟩)
  · exact hzu (mem_upSet.mpr ⟨hzL, .inr (h.2 y hy w hw z hzL hyw hwz)⟩)

variable (L lt) (G : MonotoneGate α)

/-- **The cover certificate.** The gate enables every letter of `L` at its strict
predecessors, disables every letter outside `L` at `L`, and, for every cover `y ⋖ x`,
disables `x` at `L` without the up-set of `y`. -/
def CoverCert : Prop :=
  (∀ x ∈ L, G.Enabled x (predSet L lt x)) ∧ (∀ d, d ∉ L → ¬G.Enabled d L) ∧
    ∀ p ∈ covers L lt, ¬G.Enabled p.2 (L \ upSet L lt p.1)

variable {L lt}

/-- The positive answers alone make every down-set reachable: reach the down-set without a
maximal letter, then add that letter at a superset of its predecessors. -/
theorem reachable_of_isDown (h : StrictOrderOn L lt)
    (hpred : ∀ x ∈ L, G.Enabled x (predSet L lt x)) :
    ∀ S, IsDown L lt S → Reachable G.Enabled S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Reachable.empty
    obtain ⟨x, hxS, hmax⟩ := exists_maximal_letter h hS.1 hne
    have hxL : x ∈ L := hS.1 hxS
    have hdown : IsDown L lt (S.erase x) := by
      refine ⟨(Finset.erase_subset x S).trans hS.1, fun z hz y hy hyz => ?_⟩
      have hzS := Finset.mem_of_mem_erase hz
      refine Finset.mem_erase.mpr ⟨fun hyx => ?_, hS.2 z hzS y hy hyz⟩
      rw [hyx] at hyz
      exact hmax z hzS hyz
    have hsub : predSet L lt x ⊆ S.erase x := by
      intro y hy
      obtain ⟨hyL, hyx⟩ := mem_predSet.mp hy
      refine Finset.mem_erase.mpr ⟨fun he => ?_, hS.2 x hxS y hyL hyx⟩
      rw [he] at hyx
      exact h.1 x hxL hyx
    have hr := Reachable.insert (ih (S.erase x) (Finset.erase_ssubset hxS) hdown)
      (Finset.notMem_erase x S) (G.mono x _ _ hsub (hpred x hxL))
    rwa [Finset.insert_erase hxS] at hr

/-- The certificate keeps every reachable set a down-set: a letter outside `L` is disabled
at every subset of `L`, and a letter with a missing predecessor misses a cover. -/
theorem isDown_of_reachable (h : StrictOrderOn L lt) (hc : CoverCert L lt G) :
    ∀ S, Reachable G.Enabled S → IsDown L lt S := by
  intro S hS
  induction hS with
  | empty => exact ⟨Finset.empty_subset _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  | @insert s x _ _ hen ih =>
    have hxL : x ∈ L := by
      by_contra hxL
      exact hc.2.1 x hxL (G.mono x s L ih.1 hen)
    have hpred : predSet L lt x ⊆ s := by
      by_contra hmiss
      obtain ⟨y, hys, hcov⟩ := exists_covers_notMem h ih hxL hmiss
      exact hc.2.2 (y, x) (mem_covers.mpr hcov)
        (G.mono x s _ (subset_sdiff_upSet ih hcov.1 hys) hen)
    refine ⟨Finset.insert_subset hxL ih.1, fun z hz y hy hyz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_insert_of_mem (hpred (mem_predSet.mpr ⟨hy, hyz⟩))
    · exact Finset.mem_insert_of_mem (ih.2 z hz y hy hyz)

/-- **The cover certificate forces the family.** For a strict order on `L`, a monotone gate
that gives the certificate's answers reaches exactly the down-sets of the order inside `L`. -/
theorem reachable_iff_isDown (h : StrictOrderOn L lt) (hc : CoverCert L lt G) (S : Finset α) :
    Reachable G.Enabled S ↔ IsDown L lt S :=
  ⟨isDown_of_reachable G h hc S, reachable_of_isDown G h hc.1 S⟩

/-- A gate that gives the certificate's answers has an intersection-closed family. -/
theorem interClosed_of_coverCert (h : StrictOrderOn L lt) (hc : CoverCert L lt G) :
    InterClosed (family (monotone_locallyPersistent G)) := by
  intro A B hA hB
  have hA : Reachable G.Enabled A := hA
  have hB : Reachable G.Enabled B := hB
  show Reachable G.Enabled (A ∩ B)
  rw [reachable_iff_isDown G h hc] at hA hB ⊢
  exact hA.inter hB

/-- **The answers are true.** A gate whose family is the down-sets of a strict order on `L`
gives the certificate's answers: each asked set is a down-set, so the answer is fixed by the
family. -/
theorem coverCert_of_reachable_iff (h : StrictOrderOn L lt)
    (hf : ∀ S, Reachable G.Enabled S ↔ IsDown L lt S) : CoverCert L lt G := by
  have hlp := monotone_locallyPersistent G
  refine ⟨fun x hx => ?_, fun d hd hen => ?_, fun p hp hen => ?_⟩
  · have hxp : x ∉ predSet L lt x := fun hm => h.1 x hx (mem_predSet.mp hm).2
    exact (enabled_iff hlp ((hf _).mpr (isDown_predSet h hx)) hxp).mpr
      ((hf _).mpr (isDown_insert_predSet h hx))
  · have hd' := (hf _).mp ((enabled_iff hlp ((hf L).mpr isDown_self) hd).mp hen)
    exact hd (hd'.1 (Finset.mem_insert_self d L))
  · obtain ⟨hyL, hxL, hyx, -⟩ := mem_covers.mp hp
    have hxu : p.2 ∉ L \ upSet L lt p.1 := fun hm =>
      (Finset.mem_sdiff.mp hm).2 (mem_upSet.mpr ⟨hxL, .inr hyx⟩)
    have hd := (hf _).mp
      ((enabled_iff hlp ((hf _).mpr (isDown_sdiff_upSet h hyL)) hxu).mp hen)
    rcases Finset.mem_insert.mp (hd.2 p.2 (Finset.mem_insert_self _ _) p.1 hyL hyx) with he | hm
    · rw [he] at hyx
      exact h.1 p.2 hxL hyx
    · exact (Finset.mem_sdiff.mp hm).2 (mem_upSet.mpr ⟨hyL, .inl rfl⟩)

/-- The certificate's answers hold exactly when the family is the down-sets. -/
theorem coverCert_iff (h : StrictOrderOn L lt) :
    CoverCert L lt G ↔ ∀ S, Reachable G.Enabled S ↔ IsDown L lt S :=
  ⟨fun hc => reachable_iff_isDown G h hc, coverCert_of_reachable_iff G h⟩

variable [Fintype α]

variable (L lt) in
/-- The answered pairs of the cover certificate, each with its answer. -/
def certificate : Finset ((α × Finset α) × Bool) :=
  L.image (fun x => ((x, predSet L lt x), true)) ∪
    (Finset.univ \ L).image (fun d => ((d, L), false)) ∪
    (covers L lt).image fun p => ((p.2, L \ upSet L lt p.1), false)

variable (L lt) in
/-- The certificate has at most `card α` plus the number of covers answered pairs. -/
theorem card_certificate_le :
    (certificate L lt).card ≤ Fintype.card α + (covers L lt).card := by
  have h1 := Finset.card_union_le
    (L.image (fun x => ((x, predSet L lt x), true)) ∪
      (Finset.univ \ L).image (fun d => ((d, L), false)))
    ((covers L lt).image fun p => ((p.2, L \ upSet L lt p.1), false))
  have h2 := Finset.card_union_le (L.image (fun x => ((x, predSet L lt x), true)))
    ((Finset.univ \ L).image (fun d => ((d, L), false)))
  have h3 := Finset.card_image_le (s := L) (f := fun x => ((x, predSet L lt x), true))
  have h4 := Finset.card_image_le (s := Finset.univ \ L) (f := fun d => ((d, L), false))
  have h5 := Finset.card_image_le (s := covers L lt)
    (f := fun p => ((p.2, L \ upSet L lt p.1), false))
  have h6 : (Finset.univ \ L).card + L.card = Fintype.card α := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L), Finset.card_univ]
  unfold certificate
  omega

/-- The certificate's answers are the oracle's answers at its pairs. -/
theorem coverCert_iff_certificate [∀ x s, Decidable (G.Enabled x s)] :
    CoverCert L lt G ↔ ∀ a ∈ certificate L lt, oracle G a.1.1 a.1.2 = a.2 := by
  simp only [certificate, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, hd, hc⟩ a (((⟨x, hx, rfl⟩ | ⟨d, hd', rfl⟩)) | ⟨p, hp', rfl⟩)
    · exact decide_eq_true (hp x hx)
    · exact decide_eq_false (hd d hd')
    · exact decide_eq_false (hc p hp')
  · intro h
    refine ⟨fun x hx => of_decide_eq_true (h _ (.inl (.inl ⟨x, hx, rfl⟩))),
      fun d hd => of_decide_eq_false (h _ (.inl (.inr ⟨d, hd, rfl⟩))),
      fun p hp => of_decide_eq_false (h _ (.inr ⟨p, hp, rfl⟩))⟩

/-- **Forcing.** Every monotone gate that agrees at the certificate's pairs with a gate whose
family is the down-sets of a strict order on `L` has the same family. -/
theorem reachable_iff_of_agree (h : StrictOrderOn L lt) (G' : MonotoneGate α)
    [∀ x s, Decidable (G.Enabled x s)] [∀ x s, Decidable (G'.Enabled x s)]
    (hf : ∀ S, Reachable G.Enabled S ↔ IsDown L lt S)
    (hag : ∀ a ∈ certificate L lt, oracle G' a.1.1 a.1.2 = oracle G a.1.1 a.1.2)
    (S : Finset α) : Reachable G'.Enabled S ↔ IsDown L lt S := by
  have hc := (coverCert_iff_certificate G).mp (coverCert_of_reachable_iff G h hf)
  exact reachable_iff_isDown G' h
    ((coverCert_iff_certificate G').mpr fun a ha => (hag a ha).trans (hc a ha)) S

end Certificate

/-! ## Mantel's bound for covers -/

section Mantel

variable {α : Type*} [DecidableEq α] (L : Finset α) (lt : α → α → Prop) [DecidableRel lt]

/-- The cover graph of `lt` on `L`. -/
def coverGraph : SimpleGraph L := SimpleGraph.fromRel fun a b => Covers L lt a.1 b.1

instance coverGraph_decidable : DecidableRel (coverGraph L lt).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (Covers L lt a.1 b.1 ∨ Covers L lt b.1 a.1)))

variable {L lt}

omit [DecidableEq α] [DecidableRel lt] in
/-- Two covers in a row do not make a cover. -/
theorem not_covers_of_covers {x y z : α} (hxy : Covers L lt x y) (hyz : Covers L lt y z) :
    ¬Covers L lt x z :=
  fun hxz => hxz.2.2.2 y hxy.2.1 hxy.2.2.1 hyz.2.2.1

omit [DecidableEq α] [DecidableRel lt] in
/-- Covers make no cycle of length three. -/
theorem not_covers_cycle (h : StrictOrderOn L lt) {x y z : α} (hxy : Covers L lt x y)
    (hyz : Covers L lt y z) : ¬Covers L lt z x := fun hzx =>
  h.1 x hxy.1 (h.2 x hxy.1 z hyz.2.1 x hxy.1
    (h.2 x hxy.1 y hxy.2.1 z hyz.2.1 hxy.2.2.1 hyz.2.2.1) hzx.2.2.1)

omit [DecidableEq α] [DecidableRel lt] in
/-- **The cover graph is triangle-free.** -/
theorem coverGraph_cliqueFree (h : StrictOrderOn L lt) : (coverGraph L lt).CliqueFree 3 := by
  classical
  intro s ⟨hc, hcard⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := s.card_eq_three.mp hcard
  have h1 := ((SimpleGraph.fromRel_adj _ _ _).mp (hc (by simp) (by simp) hab)).2
  have h2 := ((SimpleGraph.fromRel_adj _ _ _).mp (hc (by simp) (by simp) hbc)).2
  have h3 := ((SimpleGraph.fromRel_adj _ _ _).mp (hc (by simp) (by simp) hac)).2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact not_covers_of_covers h1 h2 h3
    | exact not_covers_of_covers h1 h3 h2
    | exact not_covers_of_covers h2 h1 h3
    | exact not_covers_of_covers h2 h3 h1
    | exact not_covers_of_covers h3 h1 h2
    | exact not_covers_of_covers h3 h2 h1
    | exact not_covers_cycle h h1 h2 h3
    | exact not_covers_cycle h h2 h1 h3

/-- **Mantel's bound for covers.** A strict partial order on `m` letters has at most
`m² / 4` covers: the cover graph is triangle-free (Turán's theorem for `r = 2`, from
Mathlib). -/
theorem card_covers_le (h : StrictOrderOn L lt) : (covers L lt).card ≤ L.card ^ 2 / 4 := by
  have hT := (coverGraph_cliqueFree h).card_edgeFinset_le (r := 2)
  simp only [Fintype.card_coe] at hT
  have hE : (coverGraph L lt).edgeFinset.card ≤ L.card ^ 2 / 4 := by
    have h0 : (L.card % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ two_pos)
    rw [h0, Nat.add_zero] at hT
    refine hT.trans ?_
    norm_num
    exact Nat.div_le_div_right (Nat.sub_le _ _)
  calc (covers L lt).card
      ≤ ((coverGraph L lt).edgeFinset.image (Sym2.map Subtype.val)).card := by
        refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => ?_)
          (fun p hp q hq hpq => ?_)
        · have hc := mem_covers.mp hp
          refine Finset.mem_image.mpr ⟨s(⟨p.1, hc.1⟩, ⟨p.2, hc.2.1⟩), ?_, rfl⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, coverGraph,
            SimpleGraph.fromRel_adj]
          refine ⟨fun he => ?_, .inl hc⟩
          have he' : p.1 = p.2 := congrArg Subtype.val he
          have hlt := hc.2.2.1
          rw [he'] at hlt
          exact h.1 _ hc.2.1 hlt
        · have hp' := mem_covers.mp (Finset.mem_coe.mp hp)
          have hq' := mem_covers.mp (Finset.mem_coe.mp hq)
          rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exfalso
            have hlt := hq'.2.2.1
            rw [← h1, ← h2] at hlt
            exact h.1 _ hp'.1 (h.2 _ hp'.1 _ hp'.2.1 _ hp'.1 hp'.2.2.1 hlt)
    _ ≤ (coverGraph L lt).edgeFinset.card := Finset.card_image_le
    _ ≤ L.card ^ 2 / 4 := hE

end Mantel

/-! ## The recognizer: discover, candidate, verify -/

section Combinators

variable {α : Type*} [DecidableEq α]

/-- One scan: the first letter of the list outside the executed word that the gate enables at
the executed set. -/
def scan (acc : List α) : List α → Query α (Option α)
  | [] => .done none
  | x :: xs =>
    if x ∈ acc then scan acc xs
    else .ask x acc.toFinset fun b => if b then .done (some x) else scan acc xs

/-- **DISCOVER.** Restart scans: execute the first enabled letter and scan again; stop when a
whole scan fails or the fuel runs out. The value is the executed word. -/
def discover (elems : List α) : ℕ → List α → Query α (List α)
  | 0, acc => .done acc
  | f + 1, acc => (scan acc elems).bind fun
    | none => .done acc
    | some x => discover elems f (acc ++ [x])

/-- **CANDIDATE.** For each letter of the word, one pass over its suffix from its prefix. The
value is the table of the executed sets. -/
def avoid (pre : List α) : List α → Query α (α → Finset α)
  | [] => .done fun _ => ∅
  | e :: rest => (pass pre rest).bind fun r =>
      (avoid (pre ++ [e]) rest).bind fun t => .done (Function.update t e r.toFinset)

/-- The candidate strict order read off the table: `e < d` when `e ≠ d` and the pass that
avoids `e` misses `d`. -/
def cand (t : α → Finset α) (e d : α) : Prop := e ≠ d ∧ d ∉ t e

instance cand_decidable (t : α → Finset α) : DecidableRel (cand t) := fun e d =>
  inferInstanceAs (Decidable (e ≠ d ∧ d ∉ t e))

variable (lt : α → α → Prop) [DecidableRel lt]

/-- The cover pairs of `lt` on the letters of a word, as a list. -/
def coverList (w : List α) : List (α × α) :=
  (w ×ˢ w).filter fun p => decide (Covers w.toFinset lt p.1 p.2)

/-- **VERIFY.** Ask every letter of the word at its strict predecessors, and for every cover
`y ⋖ x` ask `x` at the letters of the word without the up-set of `y`. -/
def verify (w : List α) : Query α Bool :=
  (Query.allOf (fun x => .ask x (predSet w.toFinset lt x) .done) w).bind fun a =>
    (Query.allOf (fun p => .ask p.2 (w.toFinset \ upSet w.toFinset lt p.1) fun b => .done !b)
      (coverList lt w)).bind fun c => .done (a && c)

/-- **The cover recognizer.** Discover a legal word of the live letters by restart scans; run
one avoidance pass per letter from its prefix; reject a candidate that is not a strict order;
verify the candidate with the cover certificate. -/
def coverRecognize (elems : List α) : Query α Bool :=
  (discover elems elems.length []).bind fun w =>
    (avoid [] w).bind fun t =>
      if StrictOrderOn w.toFinset (cand t) then verify (cand t) w else .done false

variable {lt}

/-- The list of covers holds exactly the cover pairs. -/
theorem mem_coverList {w : List α} {p : α × α} :
    p ∈ coverList lt w ↔ p ∈ covers w.toFinset lt := by
  obtain ⟨a, b⟩ := p
  rw [coverList, List.mem_filter, mem_covers, decide_eq_true_iff, List.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨List.mem_toFinset.mp h.1, List.mem_toFinset.mp h.2.1⟩, h⟩⟩

/-- On a word without repetition, the list of covers has one entry per cover. -/
theorem length_coverList {w : List α} (hw : w.Nodup) :
    (coverList lt w).length = (covers w.toFinset lt).card := by
  have hnd : (coverList lt w).Nodup := (hw.product hw).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_coverList]

variable (o : α → Finset α → Bool)

/-- A scan asks at most once per letter of the list outside the executed word. -/
theorem cost_scan_le (acc : List α) :
    ∀ xs : List α, (scan acc xs).cost o ≤ (xs.filter fun x => decide (x ∉ acc)).length
  | [] => le_rfl
  | x :: xs => by
    rw [scan]
    split
    · rename_i hx
      rw [List.filter_cons_of_neg (by simpa using hx)]
      exact cost_scan_le acc xs
    · rename_i hx
      rw [List.filter_cons_of_pos (by simpa using hx), Query.cost_ask, List.length_cons]
      refine Nat.succ_le_succ ?_
      cases o x acc.toFinset
      · exact cost_scan_le acc xs
      · exact Nat.zero_le _

/-- A scan that returns a letter found it outside the executed word, enabled there. -/
theorem run_scan_some (acc : List α) : ∀ (xs : List α) (x : α), (scan acc xs).run o = some x →
    x ∈ xs ∧ x ∉ acc ∧ o x acc.toFinset = true
  | [], _, h => by simp [scan, Query.run] at h
  | y :: xs, x, h => by
    rw [scan] at h
    split at h
    · obtain ⟨h1, h2, h3⟩ := run_scan_some acc xs x h
      exact ⟨List.mem_cons_of_mem y h1, h2, h3⟩
    · rename_i hy
      rw [Query.run] at h
      cases hb : o y acc.toFinset
      · rw [hb] at h
        obtain ⟨h1, h2, h3⟩ := run_scan_some acc xs x h
        exact ⟨List.mem_cons_of_mem y h1, h2, h3⟩
      · rw [hb] at h
        simp only [if_true, Query.run, Option.some.injEq] at h
        subst h
        exact ⟨List.mem_cons_self, hy, hb⟩

/-- A scan that returns nothing found every letter outside the executed word disabled. -/
theorem run_scan_none (acc : List α) : ∀ xs : List α, (scan acc xs).run o = none →
    ∀ x ∈ xs, x ∉ acc → o x acc.toFinset = false
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | y :: xs, h, x, hx, hxa => by
    rw [scan] at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hy hxa
      · exact run_scan_none acc xs h x hx hxa
    · rw [Query.run] at h
      cases hb : o y acc.toFinset
      · rw [hb] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact run_scan_none acc xs h x hx hxa
      · rw [hb] at h
        simp [Query.run] at h

/-- At a letter of the word, the table holds the pass over the suffix after it from the
prefix before it. -/
theorem run_avoid : ∀ (W pre : List α) (e : α), e ∈ W →
    ∃ p r, W = p ++ e :: r ∧ (avoid pre W).run o e = ((pass (pre ++ p) r).run o).toFinset
  | [], _, _, h => absurd h List.not_mem_nil
  | e' :: rest, pre, e, h => by
    simp only [avoid, Query.run_bind, Query.run]
    by_cases he : e = e'
    · subst he
      exact ⟨[], rest, rfl, by simp⟩
    · rw [Function.update_of_ne he]
      obtain ⟨p, r, hW, hr⟩ :=
        run_avoid rest (pre ++ [e']) e ((List.mem_cons.mp h).resolve_left he)
      exact ⟨e' :: p, r, by simp [hW], by rw [hr]; simp⟩

/-- The passes ask at most `m (m - 1) / 2` queries on a word of `m` letters. -/
theorem cost_avoid_le :
    ∀ W pre : List α, 2 * (avoid pre W).cost o + W.length ≤ W.length * W.length
  | [], _ => le_rfl
  | e :: rest, pre => by
    have ih := cost_avoid_le rest (pre ++ [e])
    have hp := cost_pass_le o rest pre
    simp only [avoid, Query.cost_bind, Query.cost_done, List.length_cons]
    nlinarith

/-- VERIFY passes exactly when the predecessor answers are positive and the cover answers
negative. -/
theorem run_verify_iff (w : List α) :
    (verify lt w).run o = true ↔
      (∀ x ∈ w, o x (predSet w.toFinset lt x) = true) ∧
        ∀ p ∈ covers w.toFinset lt, o p.2 (w.toFinset \ upSet w.toFinset lt p.1) = false := by
  simp only [verify, Query.run_bind, Query.run, Query.run_allOf, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', mem_coverList]

/-- VERIFY asks one query per letter of the word and one per cover. -/
theorem cost_verify_le (w : List α) :
    (verify lt w).cost o ≤ w.length + (coverList lt w).length := by
  simp only [verify, Query.cost_bind, Query.cost_done]
  have h1 := Query.cost_allOf_le o (fun x => .ask x (predSet w.toFinset lt x) .done) 1
    (fun _ => le_rfl) w
  have h2 := Query.cost_allOf_le o (fun p : α × α =>
    .ask p.2 (w.toFinset \ upSet w.toFinset lt p.1) fun b => .done !b) 1
    (fun _ => le_rfl) (coverList lt w)
  simp only [Nat.mul_one] at h1 h2
  omega

/-- In a complete list without repetition, the letters outside a word without repetition
number the length of the list minus the length of the word. -/
theorem length_filter_notMem_add {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) {acc : List α} (ha : acc.Nodup) :
    (elems.filter fun x => decide (x ∉ acc)).length + acc.length = elems.length := by
  have h1 := List.length_eq_length_filter_add (l := elems) fun x => decide (x ∉ acc)
  have h2 : (elems.filter fun x => !decide (x ∉ acc)).length = acc.length := by
    refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hnd.filter _) ha).mpr ?_)
    intro x
    simp [hall x]
  omega

omit [DecidableEq α] in
/-- A word without repetition is no longer than a complete list. -/
theorem length_le_of_nodup {elems : List α} (hall : ∀ x, x ∈ elems) {acc : List α}
    (ha : acc.Nodup) : acc.length ≤ elems.length :=
  (ha.subperm fun x _ => hall x).length_le

end Combinators

section Correct

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

omit [Fintype α] [∀ x s, Decidable (G.Enabled x s)] in
/-- A legal word extended by a fresh letter enabled at its set stays legal. -/
theorem legal_snoc {acc : List α} {x : α} (h : Legal G.Enabled acc) (hx : x ∉ acc)
    (hen : G.Enabled x acc.toFinset) : Legal G.Enabled (acc ++ [x]) := by
  show LegalFrom G.Enabled ∅ (acc ++ [x])
  rw [legalFrom_append, Finset.union_empty]
  exact ⟨h, by simpa using hx, hen, trivial⟩

/-- Discovery keeps the executed word legal, and with enough fuel it stops at a set that
disables every other letter. -/
theorem discover_spec {elems : List α} (hall : ∀ x, x ∈ elems) :
    ∀ (f : ℕ) (acc : List α), Legal G.Enabled acc →
      Legal G.Enabled ((discover elems f acc).run (oracle G)) ∧
        (Fintype.card α ≤ f + acc.length →
          ∀ d, d ∉ ((discover elems f acc).run (oracle G)).toFinset →
            ¬G.Enabled d ((discover elems f acc).run (oracle G)).toFinset)
  | 0, acc, h => by
    refine ⟨h, fun hc d hd _ => hd ?_⟩
    have hnd := (LocalPersistence.legalFrom_nodup _ _ h).1
    have hu : acc.toFinset = Finset.univ := Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _)
        (by rw [List.toFinset_card_of_nodup hnd]; simpa using hc))
    show d ∈ acc.toFinset
    rw [hu]
    exact Finset.mem_univ d
  | f + 1, acc, h => by
    simp only [discover, Query.run_bind]
    cases hr : (scan acc elems).run (oracle G) with
    | none =>
      refine ⟨h, fun _ d hd hen => ?_⟩
      have hb := run_scan_none (oracle G) acc elems hr d (hall d)
        fun hm => hd (List.mem_toFinset.mpr hm)
      exact (of_decide_eq_false hb) hen
    | some x =>
      obtain ⟨-, hxa, hen⟩ := run_scan_some (oracle G) acc elems x hr
      have ih := discover_spec hall f (acc ++ [x]) (legal_snoc G h hxa (of_decide_eq_true hen))
      refine ⟨ih.1, fun hc => ih.2 ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega

omit [Fintype α] in
/-- **The cost of discovery.** Starting from `j` executed letters, on `n` letters, with `m`
letters at the end: `2 · cost + m (m + 1) + 2 j n + j ≤ 2 (m + 1) n + j²`. From `j = 0` this
is `Σ_{i < m} (n - i) + (n - m)`. -/
theorem cost_discover_le {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    ∀ (f : ℕ) (acc : List α), Legal G.Enabled acc →
      2 * (discover elems f acc).cost (oracle G) +
          ((discover elems f acc).run (oracle G)).length *
            (((discover elems f acc).run (oracle G)).length + 1) +
          2 * acc.length * elems.length + acc.length ≤
        2 * (((discover elems f acc).run (oracle G)).length + 1) * elems.length +
          acc.length * acc.length
  | 0, acc, h => by
    have hj := length_le_of_nodup hall (LocalPersistence.legalFrom_nodup _ _ h).1
    simp only [discover, Query.cost_done, Query.run]
    nlinarith
  | f + 1, acc, h => by
    have ha := (LocalPersistence.legalFrom_nodup _ _ h).1
    have hs := (cost_scan_le (oracle G) acc elems).trans_eq
      (Nat.eq_sub_of_add_eq (length_filter_notMem_add hall hnd ha))
    have hj := length_le_of_nodup hall ha
    simp only [discover, Query.cost_bind, Query.run_bind]
    cases hr : (scan acc elems).run (oracle G) with
    | none =>
      simp only [Query.cost_done, Query.run]
      have : (scan acc elems).cost (oracle G) + acc.length ≤ elems.length := by omega
      nlinarith
    | some x =>
      obtain ⟨-, hxa, hen⟩ := run_scan_some (oracle G) acc elems x hr
      have hleg := legal_snoc G h hxa (of_decide_eq_true hen)
      have ih := cost_discover_le hall hnd f (acc ++ [x]) hleg
      have hj' := length_le_of_nodup hall (LocalPersistence.legalFrom_nodup _ _ hleg).1
      simp only [List.length_append, List.length_singleton] at ih hj'
      have : (scan acc elems).cost (oracle G) + acc.length ≤ elems.length := by omega
      nlinarith

/-- The executed word of discovery is legal, holds every live letter, and disables every
other letter. -/
theorem discover_eq_sat {elems : List α} (hall : ∀ x, x ∈ elems) :
    Legal G.Enabled ((discover elems elems.length []).run (oracle G)) ∧
      (∀ d, d ∉ ((discover elems elems.length []).run (oracle G)).toFinset →
        ¬G.Enabled d ((discover elems elems.length []).run (oracle G)).toFinset) ∧
      ((discover elems elems.length []).run (oracle G)).toFinset = sat G ∅ := by
  obtain ⟨hleg, hdead⟩ := discover_spec G hall elems.length [] trivial
  have hcard : Fintype.card α ≤ elems.length + ([] : List α).length := by
    rw [List.length_nil, Nat.add_zero, ← Finset.card_univ]
    refine (Finset.card_le_card fun x _ => List.mem_toFinset.mpr (hall x)).trans ?_
    exact List.toFinset_card_le elems
  have hdead := hdead hcard
  refine ⟨hleg, hdead, ?_⟩
  have hr := reachable_of_legalFrom Reachable.empty hleg
  rw [Finset.union_empty] at hr
  refine le_antisymm (subset_sat G ∅ hr (Finset.disjoint_empty_right _)) ?_
  refine subset_of_fixed G ?_ _ (sat_reachable G ∅) (Finset.disjoint_empty_right _)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨-, -, hxS, hen⟩ := Finset.mem_filter.mp hx
  exact hdead x hxS hen

/-- Under intersection closure, one pass over the suffix of a legal word of the live letters,
from the prefix before `e`, returns the saturation avoiding `e`. -/
theorem pass_eq_sat (hi : InterClosed (family (monotone_locallyPersistent G))) {w : List α}
    (hw : Legal G.Enabled w) (hL : w.toFinset = sat G ∅) {p r : List α} {e : α}
    (he : w = p ++ e :: r) : ((pass p r).run (oracle G)).toFinset = sat G {e} := by
  have hnd := (LocalPersistence.legalFrom_nodup _ _ hw).1
  rw [he] at hnd
  have hep : e ∉ p := fun hm => List.disjoint_of_nodup_append hnd hm List.mem_cons_self
  have her : e ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hp : Legal G.Enabled p := by
    have hw' := hw
    rw [he] at hw'
    exact ((legalFrom_append ∅ p (e :: r)).mp hw').1
  refine le_antisymm ?_ fun x hx => ?_
  · have hleg := pass_legal G r p hp
    have hr := reachable_of_legalFrom Reachable.empty hleg
    rw [Finset.union_empty] at hr
    refine subset_sat G {e} hr (Finset.disjoint_singleton_right.mpr fun hm => ?_)
    rcases mem_pass _ _ _ _ (List.mem_toFinset.mp hm) with h | h
    · exact hep h
    · exact her h
  · have hpr : ∀ x, Live G.Enabled x → PrincipalEffectiveGuard G.Enabled x := fun x hx =>
      principal_of_interClosed G hi hx
    have hfil := legal_filter_of_principal G hpr (sat_reachable G {e}) w hw
    have hxw : x ∈ w := by
      rw [← List.mem_toFinset, hL]
      exact subset_sat G ∅ (sat_reachable G {e}) (Finset.disjoint_empty_right _) hx
    have hes : e ∉ sat G {e} := fun hm =>
      Finset.disjoint_singleton_right.mp (sat_disjoint G {e}) hm
    rw [he] at hxw hfil
    rw [List.filter_append, List.filter_cons_of_neg (by simpa using hes)] at hfil
    have hfil' := ((legalFrom_append ∅ _ _).mp hfil).2
    rw [Finset.union_empty] at hfil'
    rcases List.mem_append.mp hxw with hxp | hxr
    · exact List.mem_toFinset.mpr (subset_pass _ r p x hxp)
    · rcases List.mem_cons.mp hxr with rfl | hxr
      · exact absurd hx hes
      refine List.mem_toFinset.mpr (pass_complete G r p _ _ List.filter_sublist ?_ hfil' x
        (List.mem_filter.mpr ⟨hxr, by simpa using hx⟩))
      intro y hy
      rw [List.mem_toFinset, List.mem_filter] at hy
      exact List.mem_toFinset.mpr hy.1

/-- Under intersection closure, the table of the avoidance passes holds the saturations. -/
theorem avoid_eq_sat (hi : InterClosed (family (monotone_locallyPersistent G))) {w : List α}
    (hw : Legal G.Enabled w) (hL : w.toFinset = sat G ∅) {e : α} (he : e ∈ w) :
    (avoid [] w).run (oracle G) e = sat G {e} := by
  obtain ⟨p, r, hW, hr⟩ := run_avoid (oracle G) w [] e he
  rw [hr, List.nil_append]
  exact pass_eq_sat G hi hw hL hW

/-- Two live letters that need each other are equal. -/
theorem needs_antisymm {d e : α} (hd : d ∈ sat G ∅) (hed : e ∈ needs G d)
    (hde : d ∈ needs G e) : e = d := by
  classical
  by_contra hne
  obtain ⟨R, hR, -, hdR, hen⟩ := exists_enabled_before (sat_reachable G ∅) hd
  have h1 : e ∈ insert d R := (mem_needs_iff G d e).mp hed _ (Reachable.insert hR hdR hen)
    (Finset.mem_insert_self d R)
  have h2 : e ∈ R := (Finset.mem_insert.mp h1).resolve_left hne
  exact hdR ((mem_needs_iff G e d).mp hde R hR h2)

/-- **The order of a poset antimatroid.** Under intersection closure, the reachable sets are
the down-sets, inside the live letters, of any relation that agrees there with the strict
needs relation. -/
theorem reachable_iff_isDown_needs (hi : InterClosed (family (monotone_locallyPersistent G)))
    {lt : α → α → Prop}
    (hlt : ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅, lt e d ↔ e ≠ d ∧ e ∈ needs G d) (S : Finset α) :
    Reachable G.Enabled S ↔ IsDown (sat G ∅) lt S := by
  constructor
  · intro hS
    have hSL := subset_sat G ∅ hS (Finset.disjoint_empty_right _)
    exact ⟨hSL, fun x hx y hy hyx => needs_subset G hS hx ((hlt y hy x (hSL hx)).mp hyx).2⟩
  · intro hS
    have hneeds : ∀ d ∈ sat G ∅, Reachable G.Enabled (needs G d) := fun d hd =>
      (posetCheck_eq_true_iff G).mp ((posetCheck_iff_interClosed G).mpr hi) d
        ((live_iff_mem_sat G d).mpr hd)
    have hEq : S.biUnion (needs G) = S := by
      refine le_antisymm (Finset.biUnion_subset.mpr fun d hd e he => ?_)
        fun d hd => Finset.mem_biUnion.mpr ⟨d, hd, self_mem_needs G d⟩
      by_cases hed : e = d
      · rw [hed]
        exact hd
      · have heL : e ∈ sat G ∅ := needs_subset G (sat_reachable G ∅) (hS.1 hd) he
        exact hS.2 d hd e heL ((hlt e heL d (hS.1 hd)).mpr ⟨hed, he⟩)
    rw [← hEq]
    exact reachable_biUnion_needs G S fun d hd => hneeds d (hS.1 hd)

/-- The strict needs relation is a strict partial order on the live letters. -/
theorem strictOrderOn_needs {lt : α → α → Prop}
    (hlt : ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅, lt e d ↔ e ≠ d ∧ e ∈ needs G d) :
    StrictOrderOn (sat G ∅) lt := by
  classical
  refine ⟨fun x hx h => ((hlt x hx x hx).mp h).1 rfl, fun x hx y hy z hz hxy hyz => ?_⟩
  obtain ⟨hne, hxy⟩ := (hlt x hx y hy).mp hxy
  obtain ⟨-, hyz⟩ := (hlt y hy z hz).mp hyz
  refine (hlt x hx z hz).mpr ⟨fun hxz => ?_, ?_⟩
  · subst hxz
    exact hne (needs_antisymm G hy hxy hyz)
  · exact (mem_needs_iff G z x).mpr fun X hX hzX =>
      (mem_needs_iff G y x).mp hxy X hX ((mem_needs_iff G z y).mp hyz X hX hzX)

/-- **The recognizer decides poset antimatroids.** If the candidate passes, the cover
certificate forces an intersection-closed family, whatever the passes returned; under
intersection closure the passes return the saturations, so the candidate is the order and its
certificate holds. -/
theorem coverRecognize_decides {elems : List α} (hall : ∀ x, x ∈ elems) :
    Decides (coverRecognize elems) := by
  intro G _
  obtain ⟨hwleg, hdead, hL⟩ := discover_eq_sat G hall
  set w := (discover elems elems.length []).run (oracle G) with hw
  set t := (avoid [] w).run (oracle G) with ht
  have hrun : (coverRecognize elems).run (oracle G) =
      if StrictOrderOn w.toFinset (cand t) then (verify (cand t) w).run (oracle G)
      else false := by
    simp only [coverRecognize, Query.run_bind, ← hw, ← ht]
    split_ifs <;> rfl
  rw [hrun]
  constructor
  · intro h
    by_cases hs : StrictOrderOn w.toFinset (cand t)
    · rw [if_pos hs, run_verify_iff] at h
      refine interClosed_of_coverCert G hs
        ⟨fun x hx => of_decide_eq_true (h.1 x (List.mem_toFinset.mp hx)), hdead,
          fun p hp => of_decide_eq_false (h.2 p hp)⟩
    · rw [if_neg hs] at h
      exact absurd h Bool.false_ne_true
  · intro hi
    have hlt : ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅, cand t e d ↔ e ≠ d ∧ e ∈ needs G d := by
      intro e he d _
      rw [← hL] at he
      have hte : t e = sat G {e} := avoid_eq_sat G hi hwleg hL (List.mem_toFinset.mp he)
      simp only [cand, hte, needs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hs : StrictOrderOn w.toFinset (cand t) := by
      rw [hL]
      exact strictOrderOn_needs G hlt
    have hf : ∀ S, Reachable G.Enabled S ↔ IsDown w.toFinset (cand t) S := by
      rw [hL]
      exact reachable_iff_isDown_needs G hi hlt
    have hc := coverCert_of_reachable_iff G hs hf
    rw [if_pos hs, run_verify_iff]
    exact ⟨fun x hx => decide_eq_true (hc.1 x (List.mem_toFinset.mpr hx)),
      fun p hp => decide_eq_false (hc.2.2 p hp)⟩

/-- **The cost.** On a list of `n` letters without repetition, the recognizer asks at most
`n² + n + ⌊n² / 4⌋` queries: discovery and the avoidance passes ask at most `(m + 1) n - m`
for `m` live letters, and verification at most `m` plus the number of covers. -/
theorem cost_coverRecognize_le {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    (coverRecognize elems).cost (oracle G) ≤
      elems.length * elems.length + elems.length + elems.length * elems.length / 4 := by
  obtain ⟨hwleg, -, -⟩ := discover_eq_sat G hall
  have hd := cost_discover_le G hall hnd elems.length [] trivial
  set w := (discover elems elems.length []).run (oracle G) with hw
  set t := (avoid [] w).run (oracle G) with ht
  have hwnd := (LocalPersistence.legalFrom_nodup _ _ hwleg).1
  have hm := length_le_of_nodup hall hwnd
  have ha := cost_avoid_le (oracle G) w []
  have hcost : (coverRecognize elems).cost (oracle G) =
      (discover elems elems.length []).cost (oracle G) + ((avoid [] w).cost (oracle G) +
        if StrictOrderOn w.toFinset (cand t) then (verify (cand t) w).cost (oracle G)
        else 0) := by
    simp only [coverRecognize, Query.cost_bind, ← hw, ← ht]
    split_ifs <;> rfl
  have hv : (if StrictOrderOn w.toFinset (cand t) then (verify (cand t) w).cost (oracle G)
      else 0) ≤ w.length + elems.length * elems.length / 4 := by
    split_ifs with hs
    · have h1 := cost_verify_le (lt := cand t) (oracle G) w
      rw [length_coverList hwnd] at h1
      have h2 := card_covers_le hs
      rw [List.toFinset_card_of_nodup hwnd] at h2
      have h3 : w.length ^ 2 / 4 ≤ elems.length * elems.length / 4 :=
        Nat.div_le_div_right (by rw [sq]; exact Nat.mul_le_mul hm hm)
      omega
    · exact Nat.zero_le _
  rw [hcost]
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hd
  nlinarith [Nat.mul_le_mul_right elems.length hm]

end Correct

/-- On `Fin n` the cover recognizer decides poset antimatroids with at most
`n² + n + ⌊n² / 4⌋` queries against every gate. -/
theorem exists_cover_recognizer (n : ℕ) :
    ∃ q : Query (Fin n) Bool, Decides q ∧
      ∀ (G : MonotoneGate (Fin n)) [∀ x s, Decidable (G.Enabled x s)],
        q.cost (oracle G) ≤ n * n + n + n * n / 4 := by
  refine ⟨coverRecognize (List.finRange n),
    coverRecognize_decides (fun x => List.mem_finRange x), fun G _ => ?_⟩
  have := cost_coverRecognize_le G (elems := List.finRange n) (fun x => List.mem_finRange x)
    (List.nodup_finRange n)
  simpa using this

/-! ## Sweeps and peeling: a `3/4` recognizer -/

section Peel

variable {α : Type*} [DecidableEq α]

/-- **SWEEP.** Greedy passes over all the letters, each from the word executed so far, until
a pass executes nothing or the fuel runs out. The value is the executed word, each letter
with the number of the pass that executed it. -/
def sweeps (elems : List α) : ℕ → ℕ → List (α × ℕ) → Query α (List (α × ℕ))
  | 0, _, tw => .done tw
  | f + 1, σ, tw => (pass (tw.map Prod.fst) elems).bind fun acc =>
      if acc.length = tw.length then .done tw
      else sweeps elems f (σ + 1) (tw ++ (acc.drop tw.length).map fun x => (x, σ))

/-- Peel one letter `x` against the table `t` of the earlier letters. `S` is the kept set
and `M` the letters kept after a negative answer. An earlier letter `y`, taken from the last,
that is kept and lies below no kept letter is tested: `x` is asked at the kept set without
`y`; a positive answer drops `y`, a negative one keeps it for good. -/
def peelOne (t : α → Finset α) (x : α) :
    Finset α → Finset α → List α → Query α (Finset α × Finset α)
  | S, M, [] => .done (S, M)
  | S, M, y :: ys =>
    if y ∈ S ∧ ∀ z ∈ S, y ∉ t z then
      .ask x (S.erase y) fun b =>
        if b then peelOne t x (S.erase y) M ys else peelOne t x S (insert y M) ys
    else peelOne t x S M ys

/-- **PEEL.** For each letter of the word, in order, peel it from the letters before it. The
value is the table of the kept sets: the candidate's strict predecessors. -/
def peel : List α → List α → (α → Finset α) → Query α (α → Finset α)
  | _, [], t => .done t
  | pre, x :: rest, t => (peelOne t x pre.toFinset ∅ pre.reverse).bind fun r =>
      peel (pre ++ [x]) rest (Function.update t x r.1)

/-- The candidate strict order of a table of predecessors. -/
def below (t : α → Finset α) (y x : α) : Prop := y ∈ t x

instance below_decidable (t : α → Finset α) : DecidableRel (below t) := fun y x =>
  inferInstanceAs (Decidable (y ∈ t x))

/-- **The peel recognizer.** Discover a legal word of the live letters by sweeps; peel the
strict predecessors of each letter; reject a candidate that is not a strict order; verify the
candidate with the cover certificate. -/
def peelRecognize (elems : List α) : Query α Bool :=
  (sweeps elems (elems.length + 1) 1 []).bind fun tw =>
    (peel [] (tw.map Prod.fst) fun _ => ∅).bind fun t =>
      if StrictOrderOn (tw.map Prod.fst).toFinset (below t) then
        verify (below t) (tw.map Prod.fst)
      else .done false

/-- The letters of a tagged word executed at least two passes before pass `σ`. -/
def lowSet (tw : List (α × ℕ)) (σ : ℕ) : Finset α :=
  ((tw.filter fun p => decide (p.2 + 2 ≤ σ)).map Prod.fst).toFinset

theorem mem_lowSet {tw : List (α × ℕ)} {σ : ℕ} {z : α} :
    z ∈ lowSet tw σ ↔ ∃ p ∈ tw, p.2 + 2 ≤ σ ∧ p.1 = z := by
  simp only [lowSet, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    and_assoc]

variable (o : α → Finset α → Bool)

/-- A pass extends the word it starts from. -/
theorem pass_prefix : ∀ (W acc : List α), acc <+: (pass acc W).run o
  | [], acc => List.prefix_refl acc
  | x :: W, acc => by
    rw [pass]
    split
    · exact pass_prefix W acc
    · rw [Query.run]
      cases o x acc.toFinset
      · exact pass_prefix W acc
      · exact (List.prefix_append acc [x]).trans (pass_prefix W (acc ++ [x]))

/-- A pass asks only letters outside the word it starts from. -/
theorem cost_pass_filter_le : ∀ (W acc : List α),
    (pass acc W).cost o ≤ (W.filter fun x => decide (x ∉ acc)).length
  | [], _ => Nat.le_refl 0
  | x :: W, acc => by
    rw [pass]
    split
    · rename_i hx
      rw [List.filter_cons_of_neg (by simpa using hx)]
      exact cost_pass_filter_le W acc
    · rename_i hx
      rw [List.filter_cons_of_pos (by simpa using hx), Query.cost_ask, List.length_cons]
      refine Nat.succ_le_succ ((cost_pass_filter_le W _).trans ?_)
      refine (filter_sublist_filter _ _ (fun y hy => ?_) W).length_le
      simp only [decide_eq_true_eq] at hy ⊢
      intro hm
      refine hy ?_
      cases o x acc.toFinset
      · exact hm
      · exact List.mem_append_left _ hm

/-- **The peel of one letter.** The kept set shrinks; the letters kept after a negative
answer are kept and lie below no kept letter; a positive answer at the start stays positive
at the end; a kept set that is closed under the table stays closed; each query drops a letter
or keeps one for good. -/
theorem peelOne_spec (t : α → Finset α) (x : α) : ∀ (ys : List α) (S M : Finset α),
    ys.Nodup → (∀ y ∈ ys, y ∉ M) → M ⊆ S → (∀ y ∈ M, ∀ z ∈ S, y ∉ t z) →
      ((peelOne t x S M ys).run o).1 ⊆ S ∧
      ((peelOne t x S M ys).run o).2 ⊆ ((peelOne t x S M ys).run o).1 ∧
      (∀ y ∈ ((peelOne t x S M ys).run o).2, ∀ z ∈ ((peelOne t x S M ys).run o).1, y ∉ t z) ∧
      (o x S = true → o x ((peelOne t x S M ys).run o).1 = true) ∧
      ((∀ y ∈ S, t y ⊆ S) → ∀ y ∈ ((peelOne t x S M ys).run o).1,
        t y ⊆ ((peelOne t x S M ys).run o).1) ∧
      (peelOne t x S M ys).cost o + ((peelOne t x S M ys).run o).1.card + M.card =
        S.card + ((peelOne t x S M ys).run o).2.card
  | [], S, M, _, _, hMS, hMt => by
    simp only [peelOne, Query.run, Query.cost_done]
    exact ⟨subset_rfl, hMS, hMt, id, id, by omega⟩
  | y :: ys, S, M, hnd, hM, hMS, hMt => by
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    have hM' : ∀ y' ∈ ys, y' ∉ M := fun y' h => hM y' (List.mem_cons_of_mem y h)
    rw [peelOne]
    split
    · rename_i htest
      obtain ⟨hyS, hmax⟩ := htest
      have hyM : y ∉ M := hM y List.mem_cons_self
      rw [Query.run, Query.cost_ask]
      cases hb : o x (S.erase y)
      · -- kept for good
        have ih := peelOne_spec t x ys S (insert y M) hnd'
          (fun y' h hm => by
            rcases Finset.mem_insert.mp hm with rfl | hm
            · exact hy h
            · exact hM' y' h hm)
          (Finset.insert_subset hyS hMS)
          (fun y' hy' z hz => by
            rcases Finset.mem_insert.mp hy' with rfl | hy'
            · exact hmax z hz
            · exact hMt y' hy' z hz)
        simp only [Bool.false_eq_true, if_false]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        rw [Finset.card_insert_of_notMem hyM] at h6
        omega
      · -- dropped
        have ih := peelOne_spec t x ys (S.erase y) M hnd' hM'
          (fun z hz => Finset.mem_erase.mpr ⟨fun h => hyM (h ▸ hz), hMS hz⟩)
          (fun y' hy' z hz => hMt y' hy' z (Finset.mem_of_mem_erase hz))
        simp only [if_true]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
        refine ⟨h1.trans (Finset.erase_subset y S), h2, h3, fun _ => h4 hb, fun hcl => h5 ?_, ?_⟩
        · intro y' hy' z hz
          exact Finset.mem_erase.mpr
            ⟨fun h => hmax y' (Finset.mem_of_mem_erase hy') (h ▸ hz),
              hcl y' (Finset.mem_of_mem_erase hy') hz⟩
        · have := Finset.card_erase_of_mem hyS
          have := Finset.card_pos.mpr ⟨y, hyS⟩
          omega
    · exact peelOne_spec t x ys S M hnd' hM' hMS hMt

end Peel

section PeelCorrect

variable {α : Type*} [DecidableEq α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- Tagging later letters with a later pass leaves the earlier low sets as they are. -/
theorem lowSet_append_tagged (tw : List (α × ℕ)) (B : List α) {σ s : ℕ} (hs : s ≤ σ + 1) :
    lowSet (tw ++ B.map fun x => (x, σ)) s = lowSet tw s := by
  ext z
  simp only [mem_lowSet, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨p, hp | ⟨x, -, rfl⟩, h2, rfl⟩
    · exact ⟨p, hp, h2, rfl⟩
    · exact absurd h2 (by show ¬σ + 2 ≤ s; omega)
  · rintro ⟨p, hp, h2, rfl⟩
    exact ⟨p, .inl hp, h2, rfl⟩

/-- Before pass `σ + 1`, the low set of a word executed before pass `σ` is the whole word. -/
theorem lowSet_eq_toFinset {tw : List (α × ℕ)} {σ : ℕ} (h : ∀ p ∈ tw, p.2 < σ) :
    lowSet tw (σ + 1) = (tw.map Prod.fst).toFinset := by
  ext z
  simp only [mem_lowSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, -, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, by have := h p hp; omega, rfl⟩

/-- A letter that a pass over all the letters does not execute is disabled at the word the
pass starts from. -/
theorem pass_refused {elems : List α} (hall : ∀ x, x ∈ elems) (acc : List α) {d : α}
    (hd : d ∉ (pass acc elems).run (oracle G)) : ¬G.Enabled d acc.toFinset := by
  intro hen
  have hdacc : d ∉ acc := fun h => hd (subset_pass _ elems acc d h)
  exact hd (pass_complete G elems acc [d] acc.toFinset (List.singleton_sublist.mpr (hall d))
    subset_rfl ⟨by simpa using hdacc, hen, trivial⟩ d List.mem_cons_self)

/-- **Sweeps.** From a legal tagged word whose letters were executed before pass `σ`, with
every letter of pass `s ≥ 2` disabled at the letters of the passes up to `s - 2`, and every
other letter disabled at the letters of the passes up to `σ - 2`: the sweeps extend the word,
keep these properties, stop at a word that disables every other letter, and ask at most
`(r + 1) (n - m)` queries plus, for each new letter, the number of passes from `σ` to its
own, where `r` is the number of new letters and `m` the final length. -/
theorem sweeps_spec {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    ∀ (f σ : ℕ) (tw : List (α × ℕ)),
      Legal G.Enabled (tw.map Prod.fst) → (∀ p ∈ tw, p.2 < σ) →
      (∀ p ∈ tw, 2 ≤ p.2 → ¬G.Enabled p.1 (lowSet tw p.2)) →
      (2 ≤ σ → ∀ x, x ∉ tw.map Prod.fst → ¬G.Enabled x (lowSet tw σ)) →
      elems.length < f + tw.length →
      ∃ new : List (α × ℕ), (sweeps elems f σ tw).run (oracle G) = tw ++ new ∧
        Legal G.Enabled ((tw ++ new).map Prod.fst) ∧
        (∀ p ∈ tw ++ new, 2 ≤ p.2 → ¬G.Enabled p.1 (lowSet (tw ++ new) p.2)) ∧
        (∀ d, d ∉ (tw ++ new).map Prod.fst →
          ¬G.Enabled d ((tw ++ new).map Prod.fst).toFinset) ∧
        (sweeps elems f σ tw).cost (oracle G) + new.length * σ +
            (new.length + 1) * (tw.length + new.length) ≤
          (new.length + 1) * elems.length + (new.map fun p => p.2 + 1).sum
  | 0, σ, tw, hleg, _, _, _, hfuel => by
    have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
    have := length_le_of_nodup hall hwnd
    rw [List.length_map] at this
    omega
  | f + 1, σ, tw, hleg, htag, hlay, hpend, hfuel => by
    have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
    have hpre := pass_prefix (oracle G) elems (tw.map Prod.fst)
    have hleg' := pass_legal G elems (tw.map Prod.fst) hleg
    have hc0 : (pass (tw.map Prod.fst) elems).cost (oracle G) + tw.length ≤ elems.length := by
      have h1 := cost_pass_filter_le (oracle G) elems (tw.map Prod.fst)
      have h2 := length_filter_notMem_add hall hnd hwnd
      rw [List.length_map] at h2
      omega
    set acc := (pass (tw.map Prod.fst) elems).run (oracle G) with hacc
    by_cases hlen : acc.length = tw.length
    · have heq : tw.map Prod.fst = acc := hpre.eq_of_length (by rw [List.length_map, hlen])
      refine ⟨[], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [sweeps, Query.run_bind, ← hacc, hlen, if_true, Query.run, List.append_nil]
      · rwa [List.append_nil]
      · rwa [List.append_nil]
      · rw [List.append_nil]
        intro d hd
        refine pass_refused G hall (tw.map Prod.fst) ?_
        rw [← hacc, ← heq]
        exact hd
      · simp only [sweeps, Query.cost_bind, ← hacc, hlen, if_true, Query.cost_done,
          List.length_nil, List.map_nil, List.sum_nil]
        omega
    · have hsplit : tw.map Prod.fst ++ acc.drop tw.length = acc := by
        have := List.prefix_iff_eq_append.mp hpre
        rwa [List.length_map] at this
      set B := acc.drop tw.length with hB
      have hBlen : acc.length = tw.length + B.length := by
        rw [← hsplit, List.length_append, List.length_map]
      have hmap : (tw ++ B.map fun x => (x, σ)).map Prod.fst = acc := by
        rw [List.map_append, List.map_map]
        have : (Prod.fst ∘ fun x : α => (x, σ)) = id := rfl
        rw [this, List.map_id, hsplit]
      have haccnd := (LocalPersistence.legalFrom_nodup _ _ hleg').1
      have hBnew : ∀ x ∈ B, x ∉ tw.map Prod.fst := by
        intro x hx hm
        rw [← hsplit] at haccnd
        exact List.disjoint_of_nodup_append haccnd hm hx
      obtain ⟨new₁, hrun, hl₁, hlay₁, hdead₁, hcost₁⟩ := sweeps_spec hall hnd f (σ + 1)
        (tw ++ B.map fun x => (x, σ)) (by rw [hmap]; exact hleg')
        (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact (htag p hp).trans (Nat.lt_succ_self σ)
          · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
            exact Nat.lt_succ_self σ)
        (fun p hp h2 => by
          rcases List.mem_append.mp hp with hp | hp
          · rw [lowSet_append_tagged tw B ((htag p hp).le.trans (Nat.le_succ σ))]
            exact hlay p hp h2
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            rw [lowSet_append_tagged tw B (Nat.le_succ σ)]
            exact hpend h2 x (hBnew x hx))
        (fun _ x hx => by
          rw [lowSet_append_tagged tw B le_rfl, lowSet_eq_toFinset htag]
          refine pass_refused G hall (tw.map Prod.fst) ?_
          rw [← hacc, ← hmap]
          exact hx)
        (by rw [List.length_append, List.length_map]; omega)
      have hfin := length_le_of_nodup hall (LocalPersistence.legalFrom_nodup _ _ hl₁).1
      refine ⟨(B.map fun x => (x, σ)) ++ new₁, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [sweeps, Query.run_bind, ← hacc, hlen, if_false, ← hB]
        rw [hrun, List.append_assoc]
      · rw [← List.append_assoc]
        exact hl₁
      · rw [← List.append_assoc]
        exact hlay₁
      · rw [← List.append_assoc]
        exact hdead₁
      · have hsum : (((B.map fun x => (x, σ)) ++ new₁).map fun p => p.2 + 1).sum =
            B.length * (σ + 1) + (new₁.map fun p => p.2 + 1).sum := by
          rw [List.map_append, List.sum_append, List.map_map]
          congr 1
          have : ((fun p : α × ℕ => p.2 + 1) ∘ fun x : α => (x, σ)) = fun _ => σ + 1 := rfl
          rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
        simp only [sweeps, Query.cost_bind, ← hacc, hlen, if_false, ← hB]
        rw [hsum]
        simp only [List.length_append, List.length_map] at hcost₁ hfin ⊢
        have hb1 : 1 ≤ B.length := by omega
        obtain ⟨e, he⟩ : ∃ e, elems.length = tw.length + B.length + new₁.length + e :=
          ⟨_, (Nat.add_sub_cancel' hfin).symm⟩
        rw [he] at hc0 hcost₁ ⊢
        have hbe : e ≤ B.length * e := Nat.le_mul_of_pos_left e hb1
        nlinarith [hbe, hc0, hcost₁]

/-- **The joint count.** Along a swept word, the peel of a letter and the passes that
refused it ask together at most two more queries than the letter has predecessors in the
word: a letter of pass `σ` keeps a chain of `σ - 1` letters, of which at most the top was
kept after a negative answer. -/
theorem cost_peel_add_le {tw : List (α × ℕ)} (hleg : Legal G.Enabled (tw.map Prod.fst))
    (hlay : ∀ p ∈ tw, 2 ≤ p.2 → ¬G.Enabled p.1 (lowSet tw p.2)) :
    ∀ (rest tpre : List (α × ℕ)) (t : α → Finset α), tw = tpre ++ rest →
      (∀ p ∈ tpre, t p.1 ⊆ (tpre.map Prod.fst).toFinset ∧ p.1 ∉ t p.1 ∧
        p.2 ≤ (t p.1).card + 1) →
      (peel (tpre.map Prod.fst) (rest.map Prod.fst) t).cost (oracle G) +
          (rest.map Prod.snd).sum ≤
        ∑ i ∈ Finset.range rest.length, (tpre.length + i + 2)
  | [], tpre, t, _, _ => by simp [peel, Query.cost_done]
  | (x, σ) :: rest, tpre, t, hsplit, hinv => by
    have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
    rw [hsplit, List.map_append, List.map_cons] at hwnd
    have hxpre : x ∉ tpre.map Prod.fst := fun hm =>
      List.disjoint_of_nodup_append hwnd hm List.mem_cons_self
    have hprend : (tpre.map Prod.fst).Nodup := (List.nodup_append.mp hwnd).1
    have hen : G.Enabled x (tpre.map Prod.fst).toFinset := by
      have h := hleg
      rw [hsplit, List.map_append, List.map_cons] at h
      have h2 := ((legalFrom_append ∅ _ _).mp h).2
      rw [Finset.union_empty] at h2
      exact h2.2.1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := peelOne_spec (oracle G) t x
      (tpre.map Prod.fst).reverse (tpre.map Prod.fst).toFinset ∅
      (List.nodup_reverse.mpr hprend) (fun _ _ h => absurd h (Finset.notMem_empty _))
      (Finset.empty_subset _) (fun y hy => absurd hy (Finset.notMem_empty _))
    set r := (peelOne t x (tpre.map Prod.fst).toFinset ∅
      (tpre.map Prod.fst).reverse).run (oracle G) with hr
    have hDen : G.Enabled x r.1 := of_decide_eq_true (h4 (decide_eq_true hen))
    have hclosed : ∀ y ∈ r.1, t y ⊆ r.1 := h5 fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact (hinv p hp).1
    have hcard : (tpre.map Prod.fst).toFinset.card = tpre.length := by
      rw [List.toFinset_card_of_nodup hprend, List.length_map]
    have hlevel : σ + r.2.card ≤ r.1.card + 2 ∧ σ ≤ r.1.card + 1 := by
      by_cases hσ : 2 ≤ σ
      · have hlow := hlay (x, σ)
          (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self) hσ
        have hnot : ¬r.1 ⊆ lowSet tw σ := fun hsub => hlow (G.mono x _ _ hsub hDen)
        obtain ⟨z, hz, hzlow⟩ := Finset.not_subset.mp hnot
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (h1 hz))
        have hptw : p ∈ tw := by rw [hsplit]; exact List.mem_append_left _ hp
        have hp2 : σ < p.2 + 2 := by
          by_contra hc
          exact hzlow (mem_lowSet.mpr ⟨p, hptw, by omega, rfl⟩)
        obtain ⟨-, hirr, hH⟩ := hinv p hp
        have hsub := hclosed p.1 hz
        have hdisj : Disjoint r.2 (t p.1) :=
          Finset.disjoint_left.mpr fun y hy hyt => h3 y hy p.1 hz hyt
        have hc1 : r.2.card + (t p.1).card ≤ r.1.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset h2 hsub)
        have hc2 : (t p.1).card + 1 ≤ r.1.card := by
          rw [← Finset.card_insert_of_notMem hirr]
          exact Finset.card_le_card (Finset.insert_subset hz hsub)
        omega
      · have := Finset.card_le_card h2
        omega
    have ih := cost_peel_add_le hleg hlay rest (tpre ++ [(x, σ)]) (Function.update t x r.1)
      (by rw [hsplit, List.append_assoc]; rfl) (by
        intro p hp
        have hmono : (tpre.map Prod.fst).toFinset ⊆
            ((tpre ++ [(x, σ)]).map Prod.fst).toFinset := by
          intro y hy
          rw [List.map_append, List.toFinset_append]
          exact Finset.mem_union_left _ hy
        rcases List.mem_append.mp hp with hp | hp
        · have hne : p.1 ≠ x := fun h => hxpre (h ▸ List.mem_map_of_mem hp)
          rw [Function.update_of_ne hne]
          obtain ⟨ha, hb, hc⟩ := hinv p hp
          exact ⟨ha.trans hmono, hb, hc⟩
        · rw [List.mem_singleton] at hp
          subst hp
          rw [Function.update_self]
          exact ⟨h1.trans hmono, fun hx => hxpre (List.mem_toFinset.mp (h1 hx)), hlevel.2⟩)
    rw [List.map_append, List.map_cons, List.map_nil, List.length_append,
      List.length_singleton] at ih
    have hsumeq : ∑ i ∈ Finset.range rest.length, (tpre.length + 1 + i + 2) =
        ∑ i ∈ Finset.range rest.length, (tpre.length + (i + 1) + 2) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hsumeq] at ih
    have ih : (peel (tpre.map Prod.fst ++ [x]) (rest.map Prod.fst)
        (Function.update t x r.1)).cost (oracle G) + (rest.map Prod.snd).sum ≤
        ∑ i ∈ Finset.range rest.length, (tpre.length + (i + 1) + 2) := ih
    simp only [List.map_cons, peel, Query.cost_bind, ← hr, List.sum_cons, List.length_cons]
    rw [Finset.sum_range_succ']
    rw [Finset.card_empty, hcard] at h6
    omega

/-- Twice the sum of `i + 2` over `i < n`. -/
theorem sum_range_add_two (n : ℕ) : (∑ i ∈ Finset.range n, (i + 2)) * 2 = n * (n + 3) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- The count for `m` live letters among `n` is at most the count for `n` live letters. -/
theorem sum_range_add_two_mono {m n : ℕ} (h : m ≤ n) :
    (m + 1) * (n - m) + ∑ i ∈ Finset.range m, (i + 2) ≤ ∑ i ∈ Finset.range n, (i + 2) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.succ_sub hk, Nat.mul_succ]
    omega

variable [Fintype α]

omit [Fintype α] in
/-- **The cost.** On a list of `n` letters without repetition, the peel recognizer asks at
most `n (n + 5) / 2 + ⌊n² / 4⌋` queries: with `m` live letters, the sweeps and the peels ask
at most `(m + 1) (n - m) + Σ_{i < m} (i + 2)`, and verification at most `m` plus the number
of covers. -/
theorem cost_peelRecognize_le {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    (peelRecognize elems).cost (oracle G) ≤
      elems.length * (elems.length + 5) / 2 + elems.length ^ 2 / 4 := by
  obtain ⟨new, hrun, hleg, hlay, -, hcost⟩ := sweeps_spec G hall hnd (elems.length + 1) 1 []
    trivial (fun p hp => absurd hp List.not_mem_nil) (fun p hp => absurd hp List.not_mem_nil)
    (fun h => absurd h (by decide)) (by simp)
  rw [List.nil_append] at hrun hleg hlay
  have hpeel := cost_peel_add_le G hleg hlay new [] (fun _ => ∅) (List.nil_append new).symm
    (fun p hp => absurd hp List.not_mem_nil)
  simp only [List.map_nil, List.length_nil, Nat.zero_add] at hpeel
  have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
  have hm := length_le_of_nodup hall hwnd
  rw [List.length_map] at hm
  set t := (peel [] (new.map Prod.fst) fun _ => ∅).run (oracle G) with ht
  have hcostrec : (peelRecognize elems).cost (oracle G) =
      (sweeps elems (elems.length + 1) 1 []).cost (oracle G) +
        ((peel [] (new.map Prod.fst) fun _ => ∅).cost (oracle G) +
          if StrictOrderOn (new.map Prod.fst).toFinset (below t) then
            (verify (below t) (new.map Prod.fst)).cost (oracle G) else 0) := by
    simp only [peelRecognize, Query.cost_bind, hrun, ← ht]
    split_ifs <;> rfl
  have hv : (if StrictOrderOn (new.map Prod.fst).toFinset (below t) then
      (verify (below t) (new.map Prod.fst)).cost (oracle G) else 0) ≤
      new.length + elems.length ^ 2 / 4 := by
    split_ifs with hs
    · have h1 := cost_verify_le (lt := below t) (oracle G) (new.map Prod.fst)
      rw [length_coverList hwnd, List.length_map] at h1
      have h2 := card_covers_le hs
      rw [List.toFinset_card_of_nodup hwnd, List.length_map] at h2
      have h3 : new.length ^ 2 / 4 ≤ elems.length ^ 2 / 4 :=
        Nat.div_le_div_right (Nat.pow_le_pow_left hm 2)
      omega
    · exact Nat.zero_le _
  have hsum : ∀ l : List (α × ℕ),
      (l.map fun p => p.2 + 1).sum = (l.map Prod.snd).sum + l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have hmono := sum_range_add_two_mono hm
  have htwo := sum_range_add_two elems.length
  have hmul : (new.length + 1) * elems.length =
      (new.length + 1) * new.length + (new.length + 1) * (elems.length - new.length) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm]
  have hring : elems.length * (elems.length + 5) =
      elems.length * (elems.length + 3) + 2 * elems.length := by ring
  rw [hcostrec]
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one] at hcost
  rw [hsum new, hmul] at hcost
  omega

/-- The strict needs relation of a gate. -/
def strictNeeds (e d : α) : Prop := e ≠ d ∧ e ∈ needs G d

instance strictNeeds_decidable : DecidableRel (strictNeeds G) := fun e d =>
  inferInstanceAs (Decidable (e ≠ d ∧ e ∈ needs G d))

/-- Under intersection closure, with a table that holds the strict predecessors of the kept
letters, the peel of a live letter from a down-set that holds its strict predecessors returns
them. A kept letter that the list no longer holds is a predecessor, and the list runs against
the order. -/
theorem peelOne_run_eq (hi : InterClosed (family (monotone_locallyPersistent G)))
    {t : α → Finset α} {x : α} (hx : x ∈ sat G ∅) :
    ∀ (ys : List α) (S M : Finset α), IsDown (sat G ∅) (strictNeeds G) S →
      predSet (sat G ∅) (strictNeeds G) x ⊆ S → x ∉ S →
      (∀ z ∈ S, t z = predSet (sat G ∅) (strictNeeds G) z) →
      (∀ y ∈ S, y ∉ ys → y ∈ predSet (sat G ∅) (strictNeeds G) x) →
      ys.Pairwise (fun a b => ¬strictNeeds G a b) →
      ((peelOne t x S M ys).run (oracle G)).1 = predSet (sat G ∅) (strictNeeds G) x
  | [], S, M, _, hP, _, _, hproc, _ => by
    simp only [peelOne, Query.run]
    exact Finset.Subset.antisymm (fun y hy => hproc y hy List.not_mem_nil) hP
  | y :: ys, S, M, hS, hP, hxS, ht, hproc, hpw => by
    have hf : ∀ T, Reachable G.Enabled T ↔ IsDown (sat G ∅) (strictNeeds G) T :=
      reachable_iff_isDown_needs G hi fun _ _ _ _ => Iff.rfl
    have hso : StrictOrderOn (sat G ∅) (strictNeeds G) :=
      strictOrderOn_needs G fun _ _ _ _ => Iff.rfl
    obtain ⟨hyys, hpw'⟩ := List.pairwise_cons.mp hpw
    rw [peelOne]
    split
    · rename_i htest
      obtain ⟨hyS, hmax⟩ := htest
      have hdown : IsDown (sat G ∅) (strictNeeds G) (S.erase y) := by
        refine ⟨(Finset.erase_subset y S).trans hS.1, fun z hz u hu huz => ?_⟩
        have hzS := Finset.mem_of_mem_erase hz
        refine Finset.mem_erase.mpr ⟨fun huy => ?_, hS.2 z hzS u hu huz⟩
        refine hmax z hzS ?_
        rw [ht z hzS, ← huy]
        exact mem_predSet.mpr ⟨hu, huz⟩
      have hxS' : x ∉ S.erase y := fun h => hxS (Finset.mem_of_mem_erase h)
      have hen : G.Enabled x (S.erase y) ↔ y ∉ predSet (sat G ∅) (strictNeeds G) x := by
        rw [enabled_iff (monotone_locallyPersistent G) ((hf _).mpr hdown) hxS', hf]
        constructor
        · intro hd hyP
          have := hd.2 x (Finset.mem_insert_self _ _) y (mem_predSet.mp hyP).1
            (mem_predSet.mp hyP).2
          rcases Finset.mem_insert.mp this with h | h
          · exact (mem_predSet.mp hyP).2.1 h
          · exact (Finset.mem_erase.mp h).1 rfl
        · intro hyP
          refine ⟨Finset.insert_subset hx hdown.1, fun z hz u hu huz => ?_⟩
          rcases Finset.mem_insert.mp hz with rfl | hz
          · have huP : u ∈ predSet (sat G ∅) (strictNeeds G) z := mem_predSet.mpr ⟨hu, huz⟩
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun h => hyP (h ▸ huP), hP huP⟩)
          · exact Finset.mem_insert_of_mem (hdown.2 z hz u hu huz)
      rw [Query.run]
      by_cases hyP : y ∈ predSet (sat G ∅) (strictNeeds G) x
      · have hb : oracle G x (S.erase y) = false :=
          decide_eq_false fun h => (hen.mp h) hyP
        rw [hb]
        simp only [Bool.false_eq_true, if_false]
        refine peelOne_run_eq hi hx ys S (insert y M) hS hP hxS ht (fun z hz hzys => ?_) hpw'
        by_cases hzy : z = y
        · rw [hzy]
          exact hyP
        · exact hproc z hz fun hm => (List.mem_cons.mp hm).elim hzy hzys
      · have hb : oracle G x (S.erase y) = true := decide_eq_true (hen.mpr hyP)
        rw [hb]
        simp only [if_true]
        refine peelOne_run_eq hi hx ys (S.erase y) M hdown (fun u hu => ?_) hxS'
          (fun z hz => ht z (Finset.mem_of_mem_erase hz)) (fun z hz hzys => ?_) hpw'
        · exact Finset.mem_erase.mpr ⟨fun h => hyP (h ▸ hu), hP hu⟩
        · exact hproc z (Finset.mem_of_mem_erase hz) fun hm =>
            (List.mem_cons.mp hm).elim (Finset.mem_erase.mp hz).1 hzys
    · rename_i htest
      refine peelOne_run_eq hi hx ys S M hS hP hxS ht (fun z hz hzys => ?_) hpw'
      by_cases hzy : z = y
      · subst hzy
        have hex : ∃ u ∈ S, z ∈ t u := by
          by_contra hno
          exact htest ⟨hz, fun u hu hzu => hno ⟨u, hu, hzu⟩⟩
        obtain ⟨u, hu, hzu⟩ := hex
        rw [ht u hu] at hzu
        obtain ⟨hzL, hzu⟩ := mem_predSet.mp hzu
        have huys : u ∉ z :: ys := fun hm => by
          rcases List.mem_cons.mp hm with h | h
          · exact hzu.1 h.symm
          · exact hyys u h hzu
        have huP := mem_predSet.mp (hproc u hu huys)
        exact mem_predSet.mpr ⟨hzL, hso.2 z hzL u huP.1 x hx hzu huP.2⟩
      · exact hproc z hz fun hm => (List.mem_cons.mp hm).elim hzy hzys

/-- Under intersection closure, the peel of a legal word of the live letters returns the
strict predecessors of each of its letters. -/
theorem peel_run_eq (hi : InterClosed (family (monotone_locallyPersistent G))) {w : List α}
    (hw : Legal G.Enabled w) (hL : w.toFinset = sat G ∅) :
    ∀ (rest pre : List α) (t : α → Finset α), w = pre ++ rest →
      (∀ y ∈ pre, t y = predSet (sat G ∅) (strictNeeds G) y) →
      pre.reverse.Pairwise (fun a b => ¬strictNeeds G a b) →
      ∀ y ∈ w, (peel pre rest t).run (oracle G) y = predSet (sat G ∅) (strictNeeds G) y
  | [], pre, t, hsplit, ht, _ => by
    intro y hy
    rw [hsplit, List.append_nil] at hy
    exact ht y hy
  | x :: rest, pre, t, hsplit, ht, hpw => by
    have hf : ∀ T, Reachable G.Enabled T ↔ IsDown (sat G ∅) (strictNeeds G) T :=
      reachable_iff_isDown_needs G hi fun _ _ _ _ => Iff.rfl
    have hso : StrictOrderOn (sat G ∅) (strictNeeds G) :=
      strictOrderOn_needs G fun _ _ _ _ => Iff.rfl
    have hw' := hw
    rw [hsplit] at hw'
    have hnd := (LocalPersistence.legalFrom_nodup _ _ hw').1
    have hxpre : x ∉ pre := fun hm => List.disjoint_of_nodup_append hnd hm List.mem_cons_self
    obtain ⟨hpl, hrest⟩ := (legalFrom_append ∅ pre (x :: rest)).mp hw'
    rw [Finset.union_empty] at hrest
    have hreach := reachable_of_legalFrom Reachable.empty hpl
    rw [Finset.union_empty] at hreach
    have hxL : x ∈ sat G ∅ := by
      rw [← hL, hsplit]
      exact List.mem_toFinset.mpr (List.mem_append_right _ List.mem_cons_self)
    have hxS : x ∉ pre.toFinset := fun h => hxpre (List.mem_toFinset.mp h)
    have hreach' : Reachable G.Enabled (insert x pre.toFinset) :=
      Reachable.insert hreach hxS hrest.2.1
    have hP : predSet (sat G ∅) (strictNeeds G) x ⊆ pre.toFinset := by
      intro u hu
      obtain ⟨huL, hux⟩ := mem_predSet.mp hu
      rcases Finset.mem_insert.mp
        (((hf _).mp hreach').2 x (Finset.mem_insert_self _ _) u huL hux) with h | h
      · exact absurd h hux.1
      · exact h
    have hr := peelOne_run_eq G hi hxL pre.reverse pre.toFinset ∅ ((hf _).mp hreach) hP hxS
      (fun z hz => ht z (List.mem_toFinset.mp hz))
      (fun y hy hyr => absurd (List.mem_reverse.mpr (List.mem_toFinset.mp hy)) hyr) hpw
    simp only [peel, Query.run_bind]
    refine peel_run_eq hi hw hL rest (pre ++ [x]) _ (by rw [hsplit, List.append_assoc]; rfl)
      (fun y hy => ?_) ?_
    · rcases List.mem_append.mp hy with hy | hy
      · rw [Function.update_of_ne fun h : y = x => hxpre (h ▸ hy)]
        exact ht y hy
      · rw [List.mem_singleton.mp hy, Function.update_self]
        exact hr
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.pairwise_cons]
      refine ⟨fun b hb hxb => hxS ?_, hpw⟩
      exact needs_subset G hreach (List.mem_toFinset.mpr (List.mem_reverse.mp hb)) hxb.2

/-- **The peel recognizer decides poset antimatroids.** If the candidate passes, the cover
certificate forces an intersection-closed family, whatever the peels returned; under
intersection closure the peels return the strict predecessors, so the candidate is the order
and its certificate holds. -/
theorem peelRecognize_decides {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    Decides (peelRecognize elems) := by
  intro G _
  obtain ⟨new, hrun, hleg, -, hdead, -⟩ := sweeps_spec G hall hnd (elems.length + 1) 1 []
    trivial (fun p hp => absurd hp List.not_mem_nil) (fun p hp => absurd hp List.not_mem_nil)
    (fun h => absurd h (by decide)) (by simp)
  rw [List.nil_append] at hrun hleg hdead
  set w := new.map Prod.fst with hw
  set t := (peel [] w fun _ => ∅).run (oracle G) with ht
  have hrun' : (peelRecognize elems).run (oracle G) =
      if StrictOrderOn w.toFinset (below t) then (verify (below t) w).run (oracle G)
      else false := by
    simp only [peelRecognize, Query.run_bind, hrun, ← hw, ← ht]
    split_ifs <;> rfl
  rw [hrun']
  constructor
  · intro h
    by_cases hs : StrictOrderOn w.toFinset (below t)
    · rw [if_pos hs, run_verify_iff] at h
      exact interClosed_of_coverCert G hs
        ⟨fun x hx => of_decide_eq_true (h.1 x (List.mem_toFinset.mp hx)),
          fun d hd => hdead d fun hm => hd (List.mem_toFinset.mpr hm),
          fun p hp => of_decide_eq_false (h.2 p hp)⟩
    · rw [if_neg hs] at h
      exact absurd h Bool.false_ne_true
  · intro hi
    have hL : w.toFinset = sat G ∅ := by
      have hr := reachable_of_legalFrom Reachable.empty hleg
      rw [Finset.union_empty] at hr
      refine le_antisymm (subset_sat G ∅ hr (Finset.disjoint_empty_right _)) ?_
      refine subset_of_fixed G ?_ _ (sat_reachable G ∅) (Finset.disjoint_empty_right _)
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨-, -, hxS, hen⟩ := Finset.mem_filter.mp hx
      exact hdead x (fun hm => hxS (List.mem_toFinset.mpr hm)) hen
    have hpeel := peel_run_eq G hi hleg hL w [] (fun _ => ∅) (List.nil_append w).symm
      (fun y hy => absurd hy List.not_mem_nil) List.Pairwise.nil
    have hlt : ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅, below t e d ↔ e ≠ d ∧ e ∈ needs G d := by
      intro e he d hd
      rw [← hL] at hd
      show e ∈ t d ↔ _
      rw [ht, hpeel d (List.mem_toFinset.mp hd), mem_predSet]
      exact and_iff_right he
    have hs : StrictOrderOn w.toFinset (below t) := by
      rw [hL]
      exact strictOrderOn_needs G hlt
    have hf : ∀ S, Reachable G.Enabled S ↔ IsDown w.toFinset (below t) S := by
      rw [hL]
      exact reachable_iff_isDown_needs G hi hlt
    have hc := coverCert_of_reachable_iff G hs hf
    rw [if_pos hs, run_verify_iff]
    exact ⟨fun x hx => decide_eq_true (hc.1 x (List.mem_toFinset.mpr hx)),
      fun p hp => decide_eq_false (hc.2.2 p hp)⟩

end PeelCorrect

/-- On `Fin n` the peel recognizer decides poset antimatroids with at most
`n (n + 5) / 2 + ⌊n² / 4⌋` queries against every gate. -/
theorem exists_peel_recognizer (n : ℕ) :
    ∃ q : Query (Fin n) Bool, Decides q ∧
      ∀ (G : MonotoneGate (Fin n)) [∀ x s, Decidable (G.Enabled x s)],
        q.cost (oracle G) ≤ n * (n + 5) / 2 + n ^ 2 / 4 := by
  refine ⟨peelRecognize (List.finRange n),
    peelRecognize_decides (fun x => List.mem_finRange x) (List.nodup_finRange n), fun G _ => ?_⟩
  have := cost_peelRecognize_le G (elems := List.finRange n) (fun x => List.mem_finRange x)
    (List.nodup_finRange n)
  simpa using this

/-! ## Rules for certified algorithms -/

section CertifiedRules

variable {α : Type*} {β γ : Type*} (o : α → Finset α → Bool)

/-- The positive answers known after running the algorithm from the known answers `pos`. -/
def knownAfter : List (α × Finset α) → Query α β → List (α × Finset α)
  | pos, .done _ => pos
  | pos, .ask x S next => knownAfter (if o x S then (x, S) :: pos else pos) (next (o x S))

/-- Running an algorithm keeps every known positive answer. -/
theorem mem_knownAfter : ∀ (pos : List (α × Finset α)) (q : Query α β) {e : α × Finset α},
    e ∈ pos → e ∈ knownAfter o pos q
  | _, .done _, _, h => h
  | pos, .ask x S next, e, h => by
    rw [knownAfter]
    refine mem_knownAfter _ (next (o x S)) ?_
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

/-- The answers known after a sequence are those known after its second part, run from the
answers known after its first part. -/
theorem knownAfter_bind (f : β → Query α γ) : ∀ (pos : List (α × Finset α)) (q : Query α β),
    knownAfter o pos (q.bind f) = knownAfter o (knownAfter o pos q) (f (q.run o))
  | _, .done _ => rfl
  | _, .ask x S next => knownAfter_bind f _ (next (o x S))

variable [DecidableEq α]

/-- A sequence is certified exactly when its first part is certified and its second part is
certified from the answers known after the first. -/
theorem certified_bind (f : β → Query α γ) : ∀ (pos : List (α × Finset α)) (q : Query α β),
    Certified o pos (q.bind f) ↔
      Certified o pos q ∧ Certified o (knownAfter o pos q) (f (q.run o))
  | _, .done _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | pos, .ask x S next => by
    simp only [Query.bind, Certified, knownAfter, Query.run]
    rw [certified_bind f _ (next (o x S)), and_assoc]

/-- Certification survives more known positive answers. -/
theorem certified_mono : ∀ {pos pos₂ : List (α × Finset α)} (q : Query α β),
    (∀ e ∈ pos, e ∈ pos₂) → Certified o pos q → Certified o pos₂ q
  | _, _, .done _, _, _ => trivial
  | pos, pos₂, .ask x S next, hp, ⟨hS, hn⟩ => by
    refine ⟨reachable_of_imp (fun y T ⟨U, hU, hUT⟩ => ⟨U, hp _ hU, hUT⟩) hS, ?_⟩
    refine certified_mono (next (o x S)) ?_ hn
    intro e he
    split
    · rw [if_pos (by assumption)] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hp e he)
    · rw [if_neg (by assumption)] at he
      exact hp e he

/-- A conjunction over a list is certified when each of its parts is certified from the
answers known at the start. -/
theorem certified_allOf {ι : Type*} (f : ι → Query α Bool) :
    ∀ (is : List ι) (pos : List (α × Finset α)), (∀ i ∈ is, Certified o pos (f i)) →
      Certified o pos (Query.allOf f is)
  | [], _, _ => trivial
  | i :: is, pos, h => by
    rw [Query.allOf, certified_bind, certified_bind]
    refine ⟨h i List.mem_cons_self, certified_allOf f is _ fun j hj => ?_, trivial⟩
    exact certified_mono o (f j) (fun e he => mem_knownAfter o pos (f i) he)
      (h j (List.mem_cons_of_mem i hj))

end CertifiedRules

/-! ## Known chains and known tables -/

section Knowledge

variable {α : Type*} [DecidableEq α]

/-- The answers `pos` hold the chain of the word `w`: each letter of the word is positive at
the set of the letters before it. -/
def KnowsWord (pos : List (α × Finset α)) (w : List α) : Prop :=
  ∀ p z, p ++ [z] <+: w → (z, p.toFinset) ∈ pos

/-- The answers `pos` hold the table `t` on the word `w`: each letter `z` of the word is
positive at `t z`, and `t z` lies inside the letters before `z`. -/
def KnowsTable (pos : List (α × Finset α)) (t : α → Finset α) (w : List α) : Prop :=
  ∀ p z, p ++ [z] <+: w → (z, t z) ∈ pos ∧ t z ⊆ p.toFinset

/-- A known chain survives more known positive answers. -/
theorem KnowsWord.mono {pos pos₂ : List (α × Finset α)} {w : List α}
    (hp : ∀ e ∈ pos, e ∈ pos₂) (h : KnowsWord pos w) : KnowsWord pos₂ w :=
  fun p z hz => hp _ (h p z hz)

/-- A known table survives more known positive answers. -/
theorem KnowsTable.mono {pos pos₂ : List (α × Finset α)} {t : α → Finset α} {w : List α}
    (hp : ∀ e ∈ pos, e ∈ pos₂) (h : KnowsTable pos t w) : KnowsTable pos₂ t w :=
  fun p z hz => ⟨hp _ (h p z hz).1, (h p z hz).2⟩

omit [DecidableEq α] in
/-- Every letter of a word ends a prefix of the word. -/
theorem exists_prefix_of_mem {w : List α} {z : α} (hz : z ∈ w) : ∃ p, p ++ [z] <+: w := by
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hz
  exact ⟨s, r, by rw [List.append_assoc, List.singleton_append]⟩

/-- A known table sends each letter of the word into the letters of the word. -/
theorem KnowsTable.subset {pos : List (α × Finset α)} {t : α → Finset α} {w : List α}
    (h : KnowsTable pos t w) {z : α} (hz : z ∈ w) : t z ⊆ w.toFinset := by
  obtain ⟨p, hp⟩ := exists_prefix_of_mem hz
  intro u hu
  have hmem := List.mem_toFinset.mp ((h p z hp).2 hu)
  exact List.mem_toFinset.mpr (hp.subset (List.mem_append_left _ hmem))

/-- A known chain shows the set of the word reachable. -/
theorem reachable_of_knowsWord {pos : List (α × Finset α)} {w : List α}
    (h : KnowsWord pos w) : Reachable (leastGate pos).Enabled w.toFinset :=
  reachable_of_imp (fun x _ ⟨p, hp, hpS⟩ => ⟨p.toFinset, h p x hp, hpS⟩) (reachable_wordGate w)

/-- **Closed sets are certified.** When the answers hold a table on a word, every set of
letters of the word that contains the table of each of its letters is reachable for the least
gate of the answers. -/
theorem reachable_of_knowsTable {pos : List (α × Finset α)} {t : α → Finset α} {w : List α}
    (h : KnowsTable pos t w) {S : Finset α} (hS : S ⊆ w.toFinset)
    (hcl : ∀ z ∈ S, t z ⊆ S) : Reachable (leastGate pos).Enabled S := by
  induction w using List.reverseRecOn generalizing S with
  | nil =>
    rw [List.toFinset_nil, Finset.subset_empty] at hS
    rw [hS]
    exact Reachable.empty
  | append_singleton w z ih =>
    have hpre : KnowsTable pos t w := fun p u hp => h p u (hp.trans (List.prefix_append w [z]))
    rw [toFinset_append_singleton] at hS
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have hsub : S.erase z ⊆ w.toFinset := fun u hu => by
        obtain ⟨hne, huS⟩ := Finset.mem_erase.mp hu
        exact (Finset.mem_insert.mp (hS huS)).resolve_left hne
      have hcle : ∀ u ∈ S.erase z, t u ⊆ S.erase z := fun u hu v hv => by
        obtain ⟨-, huS⟩ := Finset.mem_erase.mp hu
        have hvw := hpre.subset (List.mem_toFinset.mp (hsub hu)) hv
        exact Finset.mem_erase.mpr ⟨fun hvz => hzw (List.mem_toFinset.mp (hvz ▸ hvw)),
          hcl u huS hv⟩
      have htz := h w z (List.prefix_refl _)
      have hen : (leastGate pos).Enabled z (S.erase z) := ⟨t z, htz.1, fun v hv =>
        Finset.mem_erase.mpr ⟨fun hvz => hzw (List.mem_toFinset.mp (hvz ▸ htz.2 hv)),
          hcl z hzS hv⟩⟩
      have hr := Reachable.insert (ih hpre hsub hcle) (Finset.notMem_erase z S) hen
      rwa [Finset.insert_erase hzS] at hr
    · refine ih hpre (fun u hu => ?_) hcl
      rcases Finset.mem_insert.mp (hS hu) with rfl | hmem
      · exact List.mem_toFinset.mpr (not_not.mp fun hn => hz ⟨hu, hn⟩)
      · exact hmem

end Knowledge

/-! ## The sweeps are certified -/

section SweepsCertified

variable {α : Type*} [DecidableEq α] (o : α → Finset α → Bool)

/-- **A pass is certified.** From answers that hold the chain of a word without repetition,
a pass asks only at the set of the word executed so far, and the answers known after it hold
the chain of the word it returns, which has no repetition. -/
theorem certified_pass : ∀ (W acc : List α) (pos : List (α × Finset α)),
    KnowsWord pos acc → acc.Nodup →
      Certified o pos (pass acc W) ∧
        KnowsWord (knownAfter o pos (pass acc W)) ((pass acc W).run o) ∧
        ((pass acc W).run o).Nodup
  | [], _, _, h, hnd => ⟨trivial, h, hnd⟩
  | x :: W, acc, pos, h, hnd => by
    rw [pass]
    split
    · exact certified_pass W acc pos h hnd
    · rename_i hx
      have hr := reachable_of_knowsWord h
      cases hb : o x acc.toFinset
      · have ih := certified_pass W acc pos h hnd
        simp only [Certified, knownAfter, Query.run, hb, Bool.false_eq_true, if_false]
        exact ⟨⟨hr, ih.1⟩, ih.2⟩
      · have hk : KnowsWord ((x, acc.toFinset) :: pos) (acc ++ [x]) := by
          intro p z hp
          rcases List.prefix_concat_iff.mp hp with hp | hp
          · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hp
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h p z hp)
        have ih := certified_pass W (acc ++ [x]) _ hk (nodup_append_singleton hnd hx)
        simp only [Certified, knownAfter, Query.run, hb, if_true]
        exact ⟨⟨hr, ih.1⟩, ih.2⟩

/-- **The sweeps are certified.** From answers that hold the chain of a tagged word without
repetition, the sweeps ask only at certified sets, and the answers known after them hold the
chain of the word they return, which has no repetition. -/
theorem certified_sweeps (elems : List α) : ∀ (f σ : ℕ) (tw : List (α × ℕ))
    (pos : List (α × Finset α)), KnowsWord pos (tw.map Prod.fst) → (tw.map Prod.fst).Nodup →
      Certified o pos (sweeps elems f σ tw) ∧
        KnowsWord (knownAfter o pos (sweeps elems f σ tw))
          (((sweeps elems f σ tw).run o).map Prod.fst) ∧
        (((sweeps elems f σ tw).run o).map Prod.fst).Nodup
  | 0, _, _, _, h, hnd => ⟨trivial, h, hnd⟩
  | f + 1, σ, tw, pos, h, hnd => by
    obtain ⟨hc, hk, hn⟩ := certified_pass o elems (tw.map Prod.fst) pos h hnd
    have hpre := pass_prefix o elems (tw.map Prod.fst)
    rw [sweeps, certified_bind, knownAfter_bind, Query.run_bind]
    set acc := (pass (tw.map Prod.fst) elems).run o
    split
    · exact ⟨⟨hc, trivial⟩, h.mono fun e he => mem_knownAfter o pos _ he, hnd⟩
    · have hmap : (tw ++ (acc.drop tw.length).map fun x => (x, σ)).map Prod.fst = acc := by
        rw [List.map_append, List.map_map]
        have hid : (Prod.fst ∘ fun x : α => (x, σ)) = id := rfl
        rw [hid, List.map_id]
        have := List.prefix_iff_eq_append.mp hpre
        rwa [List.length_map] at this
      have ih := certified_sweeps elems f (σ + 1) (tw ++ (acc.drop tw.length).map fun x => (x, σ))
        _ (by rw [hmap]; exact hk) (by rw [hmap]; exact hn)
      exact ⟨⟨hc, ih.1⟩, ih.2⟩

end SweepsCertified

/-! ## The peels and the verification are certified -/

section PeelCertified

variable {α : Type*} [DecidableEq α] (o : α → Finset α → Bool)

/-- **The peel of one letter is certified.** When the answers hold a table on the word before
`x` and show `x` positive at a kept set inside that word that contains the table of each of
its letters, the peel asks only at such sets, and it returns such a kept set at which the
answers known after it show `x` positive. -/
theorem certified_peelOne (t : α → Finset α) (x : α) (pre : List α) :
    ∀ (ys : List α) (S M : Finset α) (pos : List (α × Finset α)),
      KnowsTable pos t pre → S ⊆ pre.toFinset → (∀ z ∈ S, t z ⊆ S) → (x, S) ∈ pos →
      Certified o pos (peelOne t x S M ys) ∧
        ((peelOne t x S M ys).run o).1 ⊆ pre.toFinset ∧
        (∀ z ∈ ((peelOne t x S M ys).run o).1, t z ⊆ ((peelOne t x S M ys).run o).1) ∧
        (x, ((peelOne t x S M ys).run o).1) ∈ knownAfter o pos (peelOne t x S M ys)
  | [], _, _, _, _, hS, hcl, hx => ⟨trivial, hS, hcl, hx⟩
  | y :: ys, S, M, pos, h, hS, hcl, hx => by
    rw [peelOne]
    split
    · rename_i htest
      obtain ⟨-, hmax⟩ := htest
      have hsub : S.erase y ⊆ pre.toFinset := (Finset.erase_subset y S).trans hS
      have hcle : ∀ z ∈ S.erase y, t z ⊆ S.erase y := fun z hz v hv =>
        Finset.mem_erase.mpr ⟨fun hvy => hmax z (Finset.mem_of_mem_erase hz) (hvy ▸ hv),
          hcl z (Finset.mem_of_mem_erase hz) hv⟩
      have hr := reachable_of_knowsTable h hsub hcle
      cases hb : o x (S.erase y)
      · have ih := certified_peelOne t x pre ys S (insert y M) pos h hS hcl hx
        simp only [Certified, knownAfter, Query.run, hb, Bool.false_eq_true, if_false]
        exact ⟨⟨hr, ih.1⟩, ih.2⟩
      · have ih := certified_peelOne t x pre ys (S.erase y) M ((x, S.erase y) :: pos)
          (h.mono fun e he => List.mem_cons_of_mem _ he) hsub hcle List.mem_cons_self
        simp only [Certified, knownAfter, Query.run, hb, if_true]
        exact ⟨⟨hr, ih.1⟩, ih.2⟩
    · exact certified_peelOne t x pre ys S M pos h hS hcl hx

/-- **The peel is certified.** From answers that hold the chain of a word without repetition
and a table on a prefix of it, the peel of the rest asks only at certified sets, and the
answers known after it hold the returned table on the whole word. -/
theorem certified_peel : ∀ (rest pre : List α) (t : α → Finset α) (pos : List (α × Finset α)),
    KnowsWord pos (pre ++ rest) → (pre ++ rest).Nodup → KnowsTable pos t pre →
      Certified o pos (peel pre rest t) ∧
        KnowsTable (knownAfter o pos (peel pre rest t)) ((peel pre rest t).run o) (pre ++ rest)
  | [], _, _, _, _, _, h => ⟨trivial, by rw [List.append_nil]; exact h⟩
  | x :: rest, pre, t, pos, hw, hnd, h => by
    have hsplit : pre ++ [x] ++ rest = pre ++ x :: rest := by
      rw [List.append_assoc, List.singleton_append]
    have hxpre : x ∉ pre := fun hm => List.disjoint_of_nodup_append hnd hm List.mem_cons_self
    have hcl : ∀ z ∈ pre.toFinset, t z ⊆ pre.toFinset := fun z hz =>
      h.subset (List.mem_toFinset.mp hz)
    have hx : (x, pre.toFinset) ∈ pos := hw pre x ⟨rest, hsplit⟩
    obtain ⟨hc, hsub, -, hr⟩ := certified_peelOne o t x pre pre.reverse pre.toFinset ∅ pos h
      subset_rfl hcl hx
    rw [peel, certified_bind, knownAfter_bind, Query.run_bind]
    set r := (peelOne t x pre.toFinset ∅ pre.reverse).run o
    have hk : KnowsTable (knownAfter o pos (peelOne t x pre.toFinset ∅ pre.reverse))
        (Function.update t x r.1) (pre ++ [x]) := by
      intro p z hp
      rcases List.prefix_concat_iff.mp hp with hp | hp
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hp
        rw [Function.update_self]
        exact ⟨hr, hsub⟩
      · have hz : z ≠ x := fun hzx => hxpre (by
          rw [← hzx]
          exact hp.subset (List.mem_append_right p (List.mem_singleton_self z)))
        rw [Function.update_of_ne hz]
        exact ⟨mem_knownAfter o pos _ (h p z hp).1, (h p z hp).2⟩
    have ih := certified_peel rest (pre ++ [x]) (Function.update t x r.1) _
      (by rw [hsplit]; exact hw.mono fun e he => mem_knownAfter o pos _ he)
      (by rw [hsplit]; exact hnd) hk
    rw [hsplit] at ih
    exact ⟨⟨hc, ih.1⟩, ih.2⟩

/-- **Verification is certified.** When the answers hold a table on a word and the table is a
strict order on its letters, verification asks only at sets that contain the table of each of
their letters: the strict predecessors of a letter, and the letters outside the up-set of a
letter. -/
theorem certified_verify {pos : List (α × Finset α)} {t : α → Finset α} {w : List α}
    (h : KnowsTable pos t w) (hs : StrictOrderOn w.toFinset (below t)) :
    Certified o pos (verify (below t) w) := by
  have htL : ∀ z ∈ w.toFinset, t z ⊆ w.toFinset := fun z hz =>
    h.subset (List.mem_toFinset.mp hz)
  rw [verify, certified_bind, certified_bind]
  refine ⟨certified_allOf o _ w pos fun x hx => ⟨?_, trivial⟩,
    certified_allOf o _ _ _ fun p _ => ⟨?_, trivial⟩, trivial⟩
  · refine reachable_of_knowsTable h (Finset.filter_subset _ _) fun z hz u hu => ?_
    obtain ⟨hzL, hzx⟩ := mem_predSet.mp hz
    have huL := htL z hzL hu
    exact mem_predSet.mpr ⟨huL, hs.2 u huL z hzL x (List.mem_toFinset.mpr hx) hu hzx⟩
  · refine reachable_of_knowsTable (h.mono fun e he => mem_knownAfter o pos _ he)
      Finset.sdiff_subset fun z hz u hu => ?_
    obtain ⟨hzL, hzU⟩ := Finset.mem_sdiff.mp hz
    have huL := htL z hzL hu
    refine Finset.mem_sdiff.mpr ⟨huL, fun huU => hzU ?_⟩
    obtain ⟨-, huy | hyu⟩ := mem_upSet.mp huU
    · exact mem_upSet.mpr ⟨hzL, .inr (huy ▸ hu)⟩
    · exact mem_upSet.mpr ⟨hzL, .inr (hs.2 p.1 (htL u huL hyu) u huL z hzL hyu hu)⟩

/-- **The peel recognizer is certified against every oracle.** The sweeps leave the chain of
the swept word known, the peels leave a table on it known, and verification asks only at sets
closed under that table. -/
theorem certified_peelRecognize (elems : List α) : Certified o [] (peelRecognize elems) := by
  obtain ⟨hc, hk, hn⟩ := certified_sweeps o elems (elems.length + 1) 1 [] []
    (fun p z hp => absurd (List.prefix_nil.mp hp) (by simp)) List.nodup_nil
  rw [peelRecognize, certified_bind, certified_bind]
  set w := ((sweeps elems (elems.length + 1) 1 []).run o).map Prod.fst
  obtain ⟨hpc, hpk⟩ := certified_peel o w [] (fun _ => ∅) _ (by rw [List.nil_append]; exact hk)
    (by rw [List.nil_append]; exact hn) (fun p z hp => absurd (List.prefix_nil.mp hp) (by simp))
  rw [List.nil_append] at hpk
  refine ⟨hc, hpc, ?_⟩
  split
  · exact certified_verify o hpk (by assumption)
  · trivial

end PeelCertified

/-! ## The certified lower bound applies to the peel recognizer -/

section PeelBound

variable {α : Type*} [DecidableEq α]

/-- The peel recognizer is certified against every monotone gate. -/
theorem peelRecognize_certified (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]
    (elems : List α) : Certified (oracle G) [] (peelRecognize elems) :=
  certified_peelRecognize (oracle G) elems

end PeelBound

/-- For `n ≥ 3` the peel recognizer asks at least `n (n + 1) / 2 - 4` queries against some
gate. -/
theorem exists_cost_peelRecognize_ge (n : ℕ) (hn : 3 ≤ n) :
    ∃ (G : MonotoneGate (Fin n)) (_ : ∀ x s, Decidable (G.Enabled x s)),
      n * (n + 1) / 2 - 4 ≤ (peelRecognize (List.finRange n)).cost (oracle G) :=
  exists_cost_ge_certified n hn
    (peelRecognize_decides (fun x => List.mem_finRange x) (List.nodup_finRange n))
    fun G _ _ => peelRecognize_certified G _

/-! ## The reference gate is decided at its certificate -/

section BaseCertificate

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ]

/-- **A certificate of the reference gate's shape.** For an injection `p` from the dependent
letters to the free letters: every free letter is enabled at the empty set, every dependent
letter `x` is enabled at the free letters, and `x` is disabled at everything but itself and
one free letter other than `p x`. A monotone gate with these answers has an
intersection-closed family: `x` needs every free letter but perhaps `p x`, and every other
dependent letter needs `p x`, so whether `x` needs `p x` is one fact about the gate. -/
theorem interClosed_of_baseAnswers {p : τ → β} (hp : Function.Injective p)
    (G : MonotoneGate (β ⊕ τ)) (h1 : ∀ i : β, G.Enabled (.inl i) ∅)
    (h2 : ∀ x : τ, G.Enabled (.inr x) (Finset.univ.image Sum.inl))
    (h3 : ∀ (x : τ) (i : β), i ≠ p x →
      ¬G.Enabled (.inr x) ((Finset.univ.erase (.inl i)).erase (.inr x))) :
    InterClosed (family (monotone_locallyPersistent G)) := by
  classical
  let lt : β ⊕ τ → β ⊕ τ → Prop := fun y x =>
    match y, x with
    | .inl i, .inr x =>
      i ≠ p x ∨ ¬G.Enabled (.inr x) ((Finset.univ.erase (p x)).image Sum.inl)
    | _, _ => False
  have hinl : ∀ (y : β ⊕ τ) (i : β), ¬lt y (.inl i) := by
    intro y i h
    cases y <;> exact h
  have hinr : ∀ (z : τ) (x : β ⊕ τ), ¬lt (.inr z) x := by
    intro z x h
    cases x <;> exact h
  have hso : StrictOrderOn (Finset.univ : Finset (β ⊕ τ)) lt := by
    refine ⟨fun x _ h => ?_, fun x _ y _ w _ hxy hyz => ?_⟩
    · cases x with
      | inl i => exact hinl (.inl i) i h
      | inr z => exact hinr z (.inr z) h
    · cases y with
      | inl i => exact absurd hxy (hinl x i)
      | inr z => exact absurd hyz (hinr z w)
  refine interClosed_of_coverCert G hso ⟨fun x _ => ?_, fun d hd => absurd (Finset.mem_univ d) hd,
    fun pr hpr => ?_⟩
  · cases x with
    | inl i => exact G.mono _ _ _ (Finset.empty_subset _) (h1 i)
    | inr x =>
      by_cases hbit : G.Enabled (.inr x) ((Finset.univ.erase (p x)).image Sum.inl)
      · refine G.mono _ _ _ (fun w hw => ?_) hbit
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact mem_predSet.mpr ⟨Finset.mem_univ _, .inl (Finset.mem_erase.mp hi).1⟩
      · refine G.mono _ _ _ (fun w hw => ?_) (h2 x)
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        exact mem_predSet.mpr ⟨Finset.mem_univ _, .inr hbit⟩
  · obtain ⟨-, -, hlt, -⟩ := mem_covers.mp hpr
    obtain ⟨y, x⟩ := pr
    cases y with
    | inr z => exact absurd hlt (hinr z x)
    | inl i =>
      cases x with
      | inl j => exact absurd hlt (hinl (.inl i) j)
      | inr x =>
        intro hen
        by_cases hi : i = p x
        · have hbit : ¬G.Enabled (.inr x) ((Finset.univ.erase (p x)).image Sum.inl) :=
            hlt.resolve_left fun h => h hi
          refine hbit (G.mono _ _ _ (fun w hw => ?_) hen)
          obtain ⟨-, hwu⟩ := Finset.mem_sdiff.mp hw
          cases w with
          | inl j =>
            refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨fun hj => hwu ?_,
              Finset.mem_univ _⟩, rfl⟩
            exact mem_upSet.mpr ⟨Finset.mem_univ _, .inl (by rw [hj, hi])⟩
          | inr z =>
            refine absurd (mem_upSet.mpr ⟨Finset.mem_univ _, .inr ?_⟩) hwu
            by_cases hzx : z = x
            · rw [hzx]
              exact hlt
            · exact .inl fun h => hzx (hp (h.symm.trans hi))
        · refine h3 x i hi (G.mono _ _ _ (fun w hw => ?_) hen)
          obtain ⟨-, hwu⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_erase.mpr ⟨fun h => hwu ?_, Finset.mem_erase.mpr ⟨fun h => hwu ?_,
            Finset.mem_univ _⟩⟩
          · rw [h]
            exact mem_upSet.mpr ⟨Finset.mem_univ _, .inr hlt⟩
          · rw [h]
            exact mem_upSet.mpr ⟨Finset.mem_univ _, .inl rfl⟩

/-- Ask the certificate of `interClosed_of_baseAnswers`; accept when every answer agrees, and
otherwise run a fallback recognizer. -/
def baseQuery (free : List β) (dep : List τ) (pairs : List (τ × β))
    (fallback : Query (β ⊕ τ) Bool) : Query (β ⊕ τ) Bool :=
  (Query.allOf (fun i : β => .ask (.inl i) ∅ .done) free).bind fun a =>
    (Query.allOf (fun x : τ => .ask (.inr x) (Finset.univ.image Sum.inl) .done) dep).bind
      fun b =>
        (Query.allOf (fun q : τ × β =>
          .ask (.inr q.1) ((Finset.univ.erase (.inl q.2)).erase (.inr q.1)) fun c => .done !c)
          pairs).bind fun c => if a && b && c then .done true else fallback

/-- With a deciding fallback, complete lists and an injection, `baseQuery` decides. -/
theorem baseQuery_decides {p : τ → β} (hp : Function.Injective p) {free : List β}
    {dep : List τ} {pairs : List (τ × β)} {fallback : Query (β ⊕ τ) Bool}
    (hfree : ∀ i, i ∈ free) (hdep : ∀ x, x ∈ dep)
    (hpairs : ∀ x i, i ≠ p x → (x, i) ∈ pairs) (hfb : Decides fallback) :
    Decides (baseQuery free dep pairs fallback) := by
  intro G _
  simp only [baseQuery, Query.run_bind, Query.run_allOf, Query.run]
  split_ifs with hall
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨⟨ha, hb⟩, hc⟩ := hall
    simp only [Query.run, true_iff]
    exact interClosed_of_baseAnswers hp G (fun i => of_decide_eq_true (ha i (hfree i)))
      (fun x => of_decide_eq_true (hb x (hdep x)))
      fun x i hi => of_decide_eq_false (hc (x, i) (hpairs x i hi))
  · exact hfb G

/-- Against the reference gate every answer agrees, so `baseQuery` asks only its
certificate. -/
theorem cost_baseQuery_base_le (free : List β) (dep : List τ) (pairs : List (τ × β))
    (fallback : Query (β ⊕ τ) Bool) :
    (baseQuery free dep pairs fallback).cost (oracle (base β τ)) ≤
      free.length + dep.length + pairs.length := by
  have h1 := Query.cost_allOf_le (oracle (base β τ))
    (fun i : β => (.ask (.inl i) ∅ .done : Query (β ⊕ τ) Bool)) 1 (fun _ => le_rfl) free
  have h2 := Query.cost_allOf_le (oracle (base β τ)) (fun x : τ =>
    (.ask (.inr x) (Finset.univ.image Sum.inl) .done : Query (β ⊕ τ) Bool)) 1
    (fun _ => le_rfl) dep
  have h3 := Query.cost_allOf_le (oracle (base β τ)) (fun q : τ × β =>
    (.ask (.inr q.1) ((Finset.univ.erase (.inl q.2)).erase (.inr q.1)) fun c => .done !c :
      Query (β ⊕ τ) Bool)) 1 (fun _ => le_rfl) pairs
  have hall : ((free.all fun i => oracle (base β τ) (.inl i) ∅) &&
      (dep.all fun x => oracle (base β τ) (.inr x) (Finset.univ.image Sum.inl)) &&
      (pairs.all fun q => !oracle (base β τ) (.inr q.1)
        ((Finset.univ.erase (.inl q.2)).erase (.inr q.1)))) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨⟨fun i _ => decide_eq_true trivial, fun x _ => decide_eq_true fun b => ?_⟩,
      fun q _ => decide_eq_false fun h => ?_⟩
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    · have := h q.2
      simp at this
  simp only [baseQuery, Query.cost_bind, Query.run_allOf, Query.run, hall, if_true,
    Query.cost_done]
  simp only [Nat.mul_one] at h1 h2 h3
  omega

/-- **The sharper lower bound is sharp for the reference gate.** With at least three free
and three dependent letters, and no more dependent than free letters, some deciding
algorithm asks exactly `card β * (card τ + 1)` queries against the reference gate. So no
argument that fixes this reference forces more than `cost_ge_of_decides_sharp`. -/
theorem exists_decides_cost_base (hβ : 3 ≤ Fintype.card β) (hτ : 3 ≤ Fintype.card τ)
    (hτβ : Fintype.card τ ≤ Fintype.card β) :
    ∃ q : Query (β ⊕ τ) Bool, Decides q ∧
      q.cost (oracle (base β τ)) = Fintype.card β * (Fintype.card τ + 1) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hτβ
  set pairs : Finset (τ × β) := Finset.univ.filter fun q => q.2 ≠ e q.1 with hpairs
  have hfb : Decides (peelRecognize (Finset.univ : Finset (β ⊕ τ)).toList) :=
    peelRecognize_decides (fun x => Finset.mem_toList.mpr (Finset.mem_univ x))
      (Finset.nodup_toList _)
  have hdec : Decides (baseQuery (Finset.univ : Finset β).toList (Finset.univ : Finset τ).toList
      pairs.toList (peelRecognize (Finset.univ : Finset (β ⊕ τ)).toList)) :=
    baseQuery_decides e.injective (fun i => Finset.mem_toList.mpr (Finset.mem_univ i))
      (fun x => Finset.mem_toList.mpr (Finset.mem_univ x))
      (fun x i hi => Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) hfb
  refine ⟨_, hdec, le_antisymm ?_ (cost_ge_of_decides_sharp hdec hβ hτ)⟩
  refine (cost_baseQuery_base_le _ _ _ _).trans ?_
  have hcount : pairs.card + Fintype.card τ = Fintype.card τ * Fintype.card β := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (τ × β))) fun q => q.2 ≠ e q.1
    have hgraph : ((Finset.univ : Finset (τ × β)).filter fun q => ¬q.2 ≠ e q.1) =
        Finset.univ.image fun x => (x, e x) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image]
      constructor
      · intro h
        exact ⟨q.1, Prod.ext rfl h.symm⟩
      · rintro ⟨x, rfl⟩
        rfl
    rw [hgraph, Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
      Finset.card_univ, Finset.card_univ, Fintype.card_prod] at hsplit
    exact hsplit
  rw [Finset.length_toList, Finset.length_toList, Finset.length_toList, Finset.card_univ,
    Finset.card_univ]
  have : Fintype.card β * (Fintype.card τ + 1) =
      Fintype.card τ * Fintype.card β + Fintype.card β := by ring
  omega

end BaseCertificate

/-! ## A certificate of failure -/

section Failure

variable {α : Type*} [DecidableEq α]

/-- The answered pairs along a word from a set: each letter with the set executed before
it. -/
def steps : Finset α → List α → List (α × Finset α)
  | _, [] => []
  | s, x :: v => (x, s) :: steps (insert x s) v

/-- One answered pair per letter. -/
theorem length_steps : ∀ (s : Finset α) (w : List α), (steps s w).length = w.length
  | _, [] => rfl
  | s, x :: v => congrArg Nat.succ (length_steps (insert x s) v)

/-- A legal word enables each letter at the set before it. -/
theorem enabled_of_legalFrom {E : α → Finset α → Prop} :
    ∀ (s : Finset α) (w : List α), LegalFrom E s w → ∀ p ∈ steps s w, E p.1 p.2
  | _, [], _, _, hp => absurd hp List.not_mem_nil
  | s, x :: v, ⟨_, hen, hv⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hen
    · exact enabled_of_legalFrom (insert x s) v hv p hp

/-- A word legal for one gate is legal for every gate that enables each of its steps. -/
theorem legalFrom_of_steps {E E' : α → Finset α → Prop} :
    ∀ (s : Finset α) (w : List α), LegalFrom E s w → (∀ p ∈ steps s w, E' p.1 p.2) →
      LegalFrom E' s w
  | _, [], _, _ => trivial
  | s, x :: v, ⟨hx, _, hv⟩, h => ⟨hx, h (x, s) List.mem_cons_self,
      legalFrom_of_steps (insert x s) v hv fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- **Replay.** A legal word, without the letters of a larger set, stays legal from that set:
each remaining letter is asked at a superset of its old set. -/
theorem legalFrom_filter (G : MonotoneGate α) :
    ∀ (s T : Finset α) (u : List α), LegalFrom G.Enabled s u → s ⊆ T →
      LegalFrom G.Enabled T (u.filter fun y => decide (y ∉ T))
  | _, _, [], _, _ => trivial
  | s, T, y :: v, ⟨_, hen, hv⟩, hsT => by
    by_cases hyT : y ∈ T
    · rw [List.filter_cons_of_neg (by simpa using hyT)]
      exact legalFrom_filter G (insert y s) T v hv (Finset.insert_subset hyT hsT)
    · rw [List.filter_cons_of_pos (by simpa using hyT)]
      refine ⟨hyT, G.mono y s T hsT hen, ?_⟩
      have ih := legalFrom_filter G (insert y s) (insert y T) v hv
        (Finset.insert_subset_insert y hsT)
      have hyv : y ∉ v := fun hm =>
        (LocalPersistence.legalFrom_nodup _ _ hv).2 y hm (Finset.mem_insert_self y s)
      have heq : (v.filter fun z => decide (z ∉ insert y T)) = v.filter fun z => decide (z ∉ T) :=
        List.filter_congr fun z hz => by
          have hzy : z ≠ y := fun h => hyv (h ▸ hz)
          simp [hzy]
      rwa [heq] at ih

omit [DecidableEq α] in
/-- A list with a letter that satisfies `p` splits at the first such letter. -/
theorem exists_split_first {p : α → Prop} :
    ∀ l : List α, (∃ x ∈ l, p x) → ∃ u x v, l = u ++ x :: v ∧ p x ∧ ∀ y ∈ u, ¬p y
  | [], ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | y :: l, ⟨x, hx, hpx⟩ => by
    by_cases hy : p y
    · exact ⟨[], y, l, rfl, hy, fun _ h => absurd h List.not_mem_nil⟩
    · obtain ⟨u, z, v, hl, hz, hu⟩ := exists_split_first l
        ⟨x, (List.mem_cons.mp hx).resolve_left fun h => hy (h ▸ hpx), hpx⟩
      refine ⟨y :: u, z, v, by rw [hl]; rfl, hz, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hy
      · exact hu w hw

variable [Fintype α] (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- **A certificate of failure with at most `n + 2` answers** (packet). If the family is
not closed under intersection, take reachable `A` and `B` with `A ∩ B` not reachable, let `R`
be the greatest reachable subset of `A ∩ B`, and `x` the first letter of `A ∩ B` outside `R`
in a legal word of `A`. The certificate is the positive answers along a legal word of `R`,
along the word of `A` up to `x` replayed from `R`, along the word of `B` up to `x` replayed
from `R`, and the one negative answer at `x` and `R`. The answers are true for the gate, and
no monotone gate that gives them has an intersection-closed family. -/
theorem exists_failure_certificate (h : ¬InterClosed (family (monotone_locallyPersistent G))) :
    ∃ C : Finset ((α × Finset α) × Bool), C.card ≤ Fintype.card α + 2 ∧
      (∀ a ∈ C, oracle G a.1.1 a.1.2 = a.2) ∧
      ∀ (G' : MonotoneGate α) [∀ x s, Decidable (G'.Enabled x s)],
        (∀ a ∈ C, oracle G' a.1.1 a.1.2 = a.2) →
          ¬InterClosed (family (monotone_locallyPersistent G')) := by
  simp only [InterClosed, not_forall] at h
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  have hA : Reachable G.Enabled A := hA
  have hB : Reachable G.Enabled B := hB
  have hAB : ¬Reachable G.Enabled (A ∩ B) := hAB
  set R := sat G (Finset.univ \ (A ∩ B)) with hR
  have hRr : Reachable G.Enabled R := sat_reachable G _
  have hdis : ∀ {S : Finset α}, S ⊆ A ∩ B → Disjoint S (Finset.univ \ (A ∩ B)) := fun hS =>
    Finset.disjoint_left.mpr fun y hy hy' => (Finset.mem_sdiff.mp hy').2 (hS hy)
  have hRC : R ⊆ A ∩ B := fun y hy => by
    by_contra hyC
    exact Finset.disjoint_left.mp (sat_disjoint G _) hy
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩)
  obtain ⟨a, ha, haA⟩ := exists_legal_of_reachable hA
  obtain ⟨b, hb, hbB⟩ := exists_legal_of_reachable hB
  have hex : ∃ x ∈ a, x ∈ A ∩ B ∧ x ∉ R := by
    by_contra hno
    refine hAB ?_
    have hEq : A ∩ B = R := le_antisymm (fun y hy => by
      by_contra hyR
      exact hno ⟨y, by rw [← List.mem_toFinset, haA]; exact (Finset.mem_inter.mp hy).1, hy, hyR⟩)
      hRC
    rw [hEq]
    exact hRr
  obtain ⟨u, x, v, rfl, ⟨hxC, hxR⟩, hu⟩ := exists_split_first a hex
  have hxb : x ∈ b := by
    rw [← List.mem_toFinset, hbB]
    exact (Finset.mem_inter.mp hxC).2
  obtain ⟨u', v', rfl⟩ := List.append_of_mem hxb
  -- A letter before `x` in both words lies in `R`.
  have hcommon : ∀ y, y ∈ u → y ∈ u' → y ∈ R := by
    intro y hyu hyu'
    by_contra hyR
    refine hu y hyu ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hyR⟩
    · rw [← haA]
      simp [hyu]
    · rw [← hbB]
      simp [hyu']
  have hau := (legalFrom_append ∅ u (x :: v)).mp ha
  have hbu := (legalFrom_append ∅ u' (x :: v')).mp hb
  have hux : LegalFrom G.Enabled ∅ (u ++ [x]) :=
    (legalFrom_append ∅ u [x]).mpr ⟨hau.1, hau.2.1, hau.2.2.1, trivial⟩
  have hux' : LegalFrom G.Enabled ∅ (u' ++ [x]) :=
    (legalFrom_append ∅ u' [x]).mpr ⟨hbu.1, hbu.2.1, hbu.2.2.1, trivial⟩
  have hneg : ¬G.Enabled x R := fun hen =>
    hxR (subset_sat G _ (Reachable.insert hRr hxR hen)
      (hdis (Finset.insert_subset hxC hRC)) (Finset.mem_insert_self x R))
  obtain ⟨r, hr, hrR⟩ := exists_legal_of_reachable hRr
  set bA := (u ++ [x]).filter fun y => decide (y ∉ R) with hbA
  set bB := (u' ++ [x]).filter fun y => decide (y ∉ R) with hbB
  have hlA : LegalFrom G.Enabled R bA := legalFrom_filter G ∅ R _ hux (Finset.empty_subset _)
  have hlB : LegalFrom G.Enabled R bB := legalFrom_filter G ∅ R _ hux' (Finset.empty_subset _)
  have hmA : ∀ y, y ∈ bA ↔ (y ∈ u ∨ y = x) ∧ y ∉ R := fun y => by
    simp only [hbA, List.mem_filter, List.mem_append, List.mem_singleton, decide_eq_true_eq]
  have hmB : ∀ y, y ∈ bB ↔ (y ∈ u' ∨ y = x) ∧ y ∉ R := fun y => by
    simp only [hbB, List.mem_filter, List.mem_append, List.mem_singleton, decide_eq_true_eq]
  set C : Finset ((α × Finset α) × Bool) := insert ((x, R), false)
    ((steps ∅ r ++ steps R bA ++ steps R bB).map fun p => (p, true)).toFinset with hC
  have hmemC : ∀ c ∈ C, c = ((x, R), false) ∨
      (c.2 = true ∧ (c.1 ∈ steps ∅ r ∨ c.1 ∈ steps R bA ∨ c.1 ∈ steps R bB)) := by
    intro c hc
    rw [hC, Finset.mem_insert, List.mem_toFinset, List.mem_map] at hc
    rcases hc with hc | ⟨p, hp, rfl⟩
    · exact .inl hc
    · simp only [List.mem_append] at hp
      exact .inr ⟨rfl, by tauto⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · -- The count: `R`, the new letters of the two branches and `x` are disjoint.
    have hrn := (LocalPersistence.legalFrom_nodup _ _ hr).1
    have hAn := (LocalPersistence.legalFrom_nodup _ _ hlA).1
    have hBn := (LocalPersistence.legalFrom_nodup _ _ hlB).1
    have hxA : x ∈ bA.toFinset := List.mem_toFinset.mpr ((hmA x).mpr ⟨.inr rfl, hxR⟩)
    have hxB : x ∈ bB.toFinset := List.mem_toFinset.mpr ((hmB x).mpr ⟨.inr rfl, hxR⟩)
    have h1 : (bA.toFinset.erase x).card + 1 = bA.length := by
      rw [Finset.card_erase_add_one hxA, List.toFinset_card_of_nodup hAn]
    have h2 : (bB.toFinset.erase x).card + 1 = bB.length := by
      rw [Finset.card_erase_add_one hxB, List.toFinset_card_of_nodup hBn]
    have h3 : R.card = r.length := by rw [← hrR, List.toFinset_card_of_nodup hrn]
    have hd1 : Disjoint R (bA.toFinset.erase x) := Finset.disjoint_left.mpr fun y hy hy' =>
      ((hmA y).mp (List.mem_toFinset.mp (Finset.mem_of_mem_erase hy'))).2 hy
    have hd2 : Disjoint (R ∪ bA.toFinset.erase x) (bB.toFinset.erase x) := by
      refine Finset.disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨hyx', hyB⟩ := Finset.mem_erase.mp hy'
      have hyB' := (hmB y).mp (List.mem_toFinset.mp hyB)
      rcases Finset.mem_union.mp hy with hy | hy
      · exact hyB'.2 hy
      · obtain ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
        have hyA' := (hmA y).mp (List.mem_toFinset.mp hyA)
        exact hyA'.2 (hcommon y (hyA'.1.resolve_right hyx) (hyB'.1.resolve_right hyx'))
    have hsub : R ∪ bA.toFinset.erase x ∪ bB.toFinset.erase x ⊆ Finset.univ.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨fun hyx => ?_, Finset.mem_univ y⟩
      subst hyx
      rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact hxR hy
        · exact Finset.notMem_erase _ _ hy
      · exact Finset.notMem_erase _ _ hy
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hcard
    have hlen := List.toFinset_card_le ((steps ∅ r ++ steps R bA ++ steps R bB).map
      fun p => (p, true))
    simp only [List.length_map, List.length_append, length_steps] at hlen
    have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
    refine (Finset.card_insert_le _ _).trans ?_
    omega
  · -- The answers are true for the gate.
    intro c hc
    rcases hmemC c hc with rfl | ⟨hc2, hc1⟩
    · exact decide_eq_false hneg
    · rw [hc2]
      refine decide_eq_true ?_
      rcases hc1 with hc1 | hc1 | hc1
      · exact enabled_of_legalFrom ∅ r hr _ hc1
      · exact enabled_of_legalFrom R bA hlA _ hc1
      · exact enabled_of_legalFrom R bB hlB _ hc1
  · -- They force failure of intersection closure.
    intro G' _ hG' hi'
    have hpos : ∀ p, (p ∈ steps ∅ r ∨ p ∈ steps R bA ∨ p ∈ steps R bB) → G'.Enabled p.1 p.2 := by
      intro p hp
      refine of_decide_eq_true (hG' (p, true) ?_)
      rw [hC, Finset.mem_insert, List.mem_toFinset, List.mem_map]
      refine .inr ⟨p, ?_, rfl⟩
      simp only [List.mem_append]
      tauto
    have hr' : LegalFrom G'.Enabled ∅ r := legalFrom_of_steps ∅ r hr fun p hp => hpos p (.inl hp)
    have hlA' : LegalFrom G'.Enabled R bA :=
      legalFrom_of_steps R bA hlA fun p hp => hpos p (.inr (.inl hp))
    have hlB' : LegalFrom G'.Enabled R bB :=
      legalFrom_of_steps R bB hlB fun p hp => hpos p (.inr (.inr hp))
    have hR' : Reachable G'.Enabled R := by
      have := reachable_of_legalFrom Reachable.empty hr'
      rwa [Finset.union_empty, hrR] at this
    have hPA := reachable_of_legalFrom hR' hlA'
    have hPB := reachable_of_legalFrom hR' hlB'
    have hT : Reachable G'.Enabled ((bA.toFinset ∪ R) ∩ (bB.toFinset ∪ R)) := hi' _ _ hPA hPB
    have hxT : x ∈ (bA.toFinset ∪ R) ∩ (bB.toFinset ∪ R) := Finset.mem_inter.mpr
      ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr ((hmA x).mpr ⟨.inr rfl, hxR⟩)),
        Finset.mem_union_left _ (List.mem_toFinset.mpr ((hmB x).mpr ⟨.inr rfl, hxR⟩))⟩
    obtain ⟨R', -, hR'T, hxR', hen⟩ := exists_enabled_before hT hxT
    have hR'R : R' ⊆ R := by
      intro y hy
      have hyx : y ≠ x := fun h => hxR' (h ▸ hy)
      have hyT := hR'T hy
      simp only [Finset.mem_inter, Finset.mem_union, List.mem_toFinset, hmA, hmB] at hyT
      rcases hyT with ⟨hyA | hyR, hyB | hyR'⟩
      · exact hcommon y (hyA.1.resolve_right hyx) (hyB.1.resolve_right hyx)
      · exact hyR'
      · exact hyR
      · exact hyR
    have hnegG' : oracle G' x R = false := hG' ((x, R), false) (Finset.mem_insert_self _ _)
    exact of_decide_eq_false hnegG' (G'.mono x R' R hR'R hen)

end Failure

/-! ## Decided rows -/

section Rows

/-- **The chain's certificate.** For `0 < 1 < 2` the certificate has five answered pairs,
three positive predecessor answers and two negative cover answers; the chain gate gives them,
so its reachable sets are the down-sets. -/
theorem chain_certificate_row :
    (certificate (Finset.univ : Finset (Fin 3)) (· < ·)).card = 5 ∧
      ∀ S, Reachable chainGate.Enabled S ↔ IsDown Finset.univ (· < ·) S := by
  have h : ∀ a ∈ certificate (Finset.univ : Finset (Fin 3)) (· < ·),
      oracle chainGate a.1.1 a.1.2 = a.2 := by decide
  have hs : StrictOrderOn (Finset.univ : Finset (Fin 3)) (· < ·) := by decide
  exact ⟨by decide,
    reachable_iff_isDown chainGate hs ((coverCert_iff_certificate chainGate).mpr h)⟩

/-- **The chain passes**, with 11 queries; the bound for three letters is 14. -/
theorem chain_cover_row :
    (coverRecognize (List.finRange 3)).run (oracle chainGate) = true ∧
      (coverRecognize (List.finRange 3)).cost (oracle chainGate) = 11 := by
  decide

/-- **The disjunction fails**, with 15 queries. -/
theorem or_cover_row :
    (coverRecognize (List.finRange 4)).run (oracle orGate) = false ∧
      (coverRecognize (List.finRange 4)).cost (oracle orGate) = 15 := by
  decide

/-- **The gate of `three` fails**, with 10 queries. -/
theorem three_cover_row :
    (coverRecognize (List.finRange 3)).run (oracle threeGate) = false ∧
      (coverRecognize (List.finRange 3)).cost (oracle threeGate) = 10 := by
  decide

/-- **The adversary's pair.** On two free letters and one dependent letter the reference
gate passes with 11 queries and the changed gate fails with 9. -/
theorem adversary_cover_row :
    (coverRecognize [.inl 0, .inl 1, .inr 0]).run (oracle (base (Fin 2) (Fin 1))) = true ∧
      (coverRecognize [.inl 0, .inl 1, .inr 0]).cost (oracle (base (Fin 2) (Fin 1))) = 11 ∧
      (coverRecognize [.inl 0, .inl 1, .inr 0]).run
        (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) = false ∧
      (coverRecognize [.inl 0, .inl 1, .inr 0]).cost
        (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) = 9 := by
  decide

/-- **The peel recognizer on the same gates.** The chain passes with 10 queries, the
disjunction fails with 16 and the gate of `three` with 10; on the adversary's pair the
reference gate passes with 11 and the changed gate fails with 10. -/
theorem peel_rows :
    ((peelRecognize (List.finRange 3)).run (oracle chainGate) = true ∧
      (peelRecognize (List.finRange 3)).cost (oracle chainGate) = 10) ∧
    ((peelRecognize (List.finRange 4)).run (oracle orGate) = false ∧
      (peelRecognize (List.finRange 4)).cost (oracle orGate) = 16) ∧
    ((peelRecognize (List.finRange 3)).run (oracle threeGate) = false ∧
      (peelRecognize (List.finRange 3)).cost (oracle threeGate) = 10) ∧
    ((peelRecognize [.inl 0, .inl 1, .inr 0]).run (oracle (base (Fin 2) (Fin 1))) = true ∧
      (peelRecognize [.inl 0, .inl 1, .inr 0]).cost (oracle (base (Fin 2) (Fin 1))) = 11) ∧
    (peelRecognize [.inl 0, .inl 1, .inr 0]).run
        (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) = false ∧
      (peelRecognize [.inl 0, .inl 1, .inr 0]).cost
        (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) = 10 := by
  decide

/-- The guard of a layered order on four letters: `3` is free, `1` and `2` need `3`, and `0`
needs the other three. -/
def layeredEnabled (x : Fin 4) (s : Finset (Fin 4)) : Prop :=
  (x.val ≤ 2 → (3 : Fin 4) ∈ s) ∧ (x.val = 0 → (1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s)

/-- The gate of the layered order. -/
def layeredGate : MonotoneGate (Fin 4) where
  Enabled := layeredEnabled
  mono := fun _ _ _ hst h =>
    ⟨fun hx => hst (h.1 hx), fun hx => ⟨hst (h.2 hx).1, hst (h.2 hx).2⟩⟩

instance layeredGate_decidable : ∀ x s, Decidable (layeredGate.Enabled x s) := fun x s =>
  inferInstanceAs (Decidable
    ((x.val ≤ 2 → (3 : Fin 4) ∈ s) ∧ (x.val = 0 → (1 : Fin 4) ∈ s ∧ (2 : Fin 4) ∈ s)))

/-- **The count is attained up to one on four letters.** On the layered order, scanned from
the top, the peel recognizer passes with 21 queries; `cost_peelRecognize_le` gives 22. -/
theorem peel_layered_row :
    (peelRecognize (List.finRange 4)).run (oracle layeredGate) = true ∧
      (peelRecognize (List.finRange 4)).cost (oracle layeredGate) = 21 := by
  decide

end Rows

end Minerva.Order.PosetRecognitionCertificates

/-- info: 'Minerva.Order.PosetRecognitionCertificates.StrictOrderOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.StrictOrderOn

/-- info: 'Minerva.Order.PosetRecognitionCertificates.IsDown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.IsDown

/-- info: 'Minerva.Order.PosetRecognitionCertificates.Covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.Covers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.decidableStrictOrderOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.decidableStrictOrderOn

/-- info: 'Minerva.Order.PosetRecognitionCertificates.predSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.predSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.decidableCovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.decidableCovers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.upSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.upSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.covers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_predSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_predSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_upSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_upSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_covers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_maximal_letter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_maximal_letter

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_covers_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_covers_notMem

/-- info: 'Minerva.Order.PosetRecognitionCertificates.subset_sdiff_upSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.subset_sdiff_upSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.isDown_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.isDown_self

/-- info: 'Minerva.Order.PosetRecognitionCertificates.IsDown.inter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.IsDown.inter

/-- info: 'Minerva.Order.PosetRecognitionCertificates.isDown_predSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.isDown_predSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.isDown_insert_predSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.isDown_insert_predSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.isDown_sdiff_upSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.isDown_sdiff_upSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.CoverCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.CoverCert

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_of_isDown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_of_isDown

/-- info: 'Minerva.Order.PosetRecognitionCertificates.isDown_of_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.isDown_of_reachable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_iff_isDown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_iff_isDown

/-- info: 'Minerva.Order.PosetRecognitionCertificates.interClosed_of_coverCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.interClosed_of_coverCert

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverCert_of_reachable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverCert_of_reachable_iff

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverCert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverCert_iff

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certificate

/-- info: 'Minerva.Order.PosetRecognitionCertificates.card_certificate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.card_certificate_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverCert_iff_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverCert_iff_certificate

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_iff_of_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_iff_of_agree

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverGraph

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverGraph_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverGraph_decidable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.not_covers_of_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.not_covers_of_covers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.not_covers_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.not_covers_cycle

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverGraph_cliqueFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverGraph_cliqueFree

/-- info: 'Minerva.Order.PosetRecognitionCertificates.card_covers_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.card_covers_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.scan

/-- info: 'Minerva.Order.PosetRecognitionCertificates.discover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.discover

/-- info: 'Minerva.Order.PosetRecognitionCertificates.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.avoid

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cand

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cand_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cand_decidable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverList

/-- info: 'Minerva.Order.PosetRecognitionCertificates.verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.verify

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverRecognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverRecognize

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_coverList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_coverList

/-- info: 'Minerva.Order.PosetRecognitionCertificates.length_coverList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.length_coverList

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_scan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_scan_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.run_scan_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.run_scan_some

/-- info: 'Minerva.Order.PosetRecognitionCertificates.run_scan_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.run_scan_none

/-- info: 'Minerva.Order.PosetRecognitionCertificates.run_avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.run_avoid

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_avoid_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_avoid_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.run_verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.run_verify_iff

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_verify_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_verify_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.length_filter_notMem_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.length_filter_notMem_add

/-- info: 'Minerva.Order.PosetRecognitionCertificates.length_le_of_nodup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.length_le_of_nodup

/-- info: 'Minerva.Order.PosetRecognitionCertificates.legal_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.legal_snoc

/-- info: 'Minerva.Order.PosetRecognitionCertificates.discover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.discover_spec

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_discover_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_discover_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.discover_eq_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.discover_eq_sat

/-- info: 'Minerva.Order.PosetRecognitionCertificates.pass_eq_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.pass_eq_sat

/-- info: 'Minerva.Order.PosetRecognitionCertificates.avoid_eq_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.avoid_eq_sat

/-- info: 'Minerva.Order.PosetRecognitionCertificates.needs_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.needs_antisymm

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_iff_isDown_needs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_iff_isDown_needs

/-- info: 'Minerva.Order.PosetRecognitionCertificates.strictOrderOn_needs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.strictOrderOn_needs

/-- info: 'Minerva.Order.PosetRecognitionCertificates.coverRecognize_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.coverRecognize_decides

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_coverRecognize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_coverRecognize_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_cover_recognizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_cover_recognizer

/-- info: 'Minerva.Order.PosetRecognitionCertificates.steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.steps

/-- info: 'Minerva.Order.PosetRecognitionCertificates.length_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.length_steps

/-- info: 'Minerva.Order.PosetRecognitionCertificates.enabled_of_legalFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.enabled_of_legalFrom

/-- info: 'Minerva.Order.PosetRecognitionCertificates.legalFrom_of_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.legalFrom_of_steps

/-- info: 'Minerva.Order.PosetRecognitionCertificates.legalFrom_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.legalFrom_filter

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_split_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_split_first

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_failure_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_failure_certificate

/-- info: 'Minerva.Order.PosetRecognitionCertificates.chain_certificate_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.chain_certificate_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.chain_cover_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.chain_cover_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.or_cover_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.or_cover_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.three_cover_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.three_cover_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.adversary_cover_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.adversary_cover_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.sweeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.sweeps

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelOne

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peel

/-- info: 'Minerva.Order.PosetRecognitionCertificates.below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.below

/-- info: 'Minerva.Order.PosetRecognitionCertificates.below_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.below_decidable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelRecognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelRecognize

/-- info: 'Minerva.Order.PosetRecognitionCertificates.lowSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.lowSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_lowSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_lowSet

/-- info: 'Minerva.Order.PosetRecognitionCertificates.pass_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.pass_prefix

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_pass_filter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_pass_filter_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelOne_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelOne_spec

/-- info: 'Minerva.Order.PosetRecognitionCertificates.lowSet_append_tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.lowSet_append_tagged

/-- info: 'Minerva.Order.PosetRecognitionCertificates.lowSet_eq_toFinset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.lowSet_eq_toFinset

/-- info: 'Minerva.Order.PosetRecognitionCertificates.pass_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.pass_refused

/-- info: 'Minerva.Order.PosetRecognitionCertificates.sweeps_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.sweeps_spec

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_peel_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_peel_add_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.sum_range_add_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.sum_range_add_two

/-- info: 'Minerva.Order.PosetRecognitionCertificates.sum_range_add_two_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.sum_range_add_two_mono

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_peelRecognize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_peelRecognize_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.strictNeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.strictNeeds

/-- info: 'Minerva.Order.PosetRecognitionCertificates.strictNeeds_decidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.strictNeeds_decidable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelOne_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelOne_run_eq

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peel_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peel_run_eq

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelRecognize_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelRecognize_decides

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_peel_recognizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_peel_recognizer

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peel_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peel_rows

/-- info: 'Minerva.Order.PosetRecognitionCertificates.interClosed_of_baseAnswers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.interClosed_of_baseAnswers

/-- info: 'Minerva.Order.PosetRecognitionCertificates.baseQuery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.baseQuery

/-- info: 'Minerva.Order.PosetRecognitionCertificates.baseQuery_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.baseQuery_decides

/-- info: 'Minerva.Order.PosetRecognitionCertificates.cost_baseQuery_base_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.cost_baseQuery_base_le

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_decides_cost_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_decides_cost_base

/-- info: 'Minerva.Order.PosetRecognitionCertificates.layeredEnabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.layeredEnabled

/-- info: 'Minerva.Order.PosetRecognitionCertificates.layeredGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.layeredGate

/-- info: 'Minerva.Order.PosetRecognitionCertificates.layeredGate_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.layeredGate_decidable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peel_layered_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peel_layered_row

/-- info: 'Minerva.Order.PosetRecognitionCertificates.knownAfter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.knownAfter

/-- info: 'Minerva.Order.PosetRecognitionCertificates.mem_knownAfter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.mem_knownAfter

/-- info: 'Minerva.Order.PosetRecognitionCertificates.knownAfter_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.knownAfter_bind

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_bind

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_mono

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_allOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_allOf

/-- info: 'Minerva.Order.PosetRecognitionCertificates.KnowsWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.KnowsWord

/-- info: 'Minerva.Order.PosetRecognitionCertificates.KnowsTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.KnowsTable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.KnowsWord.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.KnowsWord.mono

/-- info: 'Minerva.Order.PosetRecognitionCertificates.KnowsTable.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.KnowsTable.mono

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_prefix_of_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_prefix_of_mem

/-- info: 'Minerva.Order.PosetRecognitionCertificates.KnowsTable.subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.KnowsTable.subset

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_of_knowsWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_of_knowsWord

/-- info: 'Minerva.Order.PosetRecognitionCertificates.reachable_of_knowsTable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.reachable_of_knowsTable

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_pass

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_sweeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_sweeps

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_peelOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_peelOne

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_peel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_peel

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_verify

/-- info: 'Minerva.Order.PosetRecognitionCertificates.certified_peelRecognize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.certified_peelRecognize

/-- info: 'Minerva.Order.PosetRecognitionCertificates.peelRecognize_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.peelRecognize_certified

/-- info: 'Minerva.Order.PosetRecognitionCertificates.exists_cost_peelRecognize_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionCertificates.exists_cost_peelRecognize_ge

/- Theorems over the extracted span algebra.

   Every theorem below speaks about the definitions Aeneas generated from
   minerva/src/metis/span.rs (Span/Funs.lean). Nothing here restates the code: a
   proof that breaks after regeneration is a finding about the input or
   translation pins. The theorem's immediate subject is still the generated
   definition.

   The file has four layers.

   1. External-model algebra: the NonZero hand model's laws are pinned. The
      `mk?` and `denote` operations round-trip, `denote` is injective,
      and every comparison operation agrees with the natural-number
      order. The model itself is the extraction's recorded trusted
      boundary (Span/Model.lean).
   2. Characterization: each extracted operation equals one closed
      `ok` expression. Model success is a corollary: the generated
      definition returns neither `fail` nor `div`.
   3. Denotation: a span means the interval set `Icc (lo s) (hi s)` on
      its station. `coalesce` is exactly interval union on the touching
      case, `split_at` is exactly disjoint partition, and `len` is
      exactly cardinality. These are the statements the Rust property
      tests sample and Kani bit-blasts; here they are stated against
      Mathlib's interval sets and hold by kernel check.
   4. Algebra: commutativity, associativity where defined, and the
      split/coalesce section law, at the extracted-code level.

   The `len_spec` and `split_at` proofs consume both Rust type
   disciplines: the constructor invariant `start <= end` arrives as a
   `Valid` hypothesis, and the `NonZeroU64` niche arrives as the subtype
   property. Drop either and the corresponding obligation fails: the
   extraction prices the type discipline, which is the pilot's point.

   Axiom hygiene: the `#guard_msgs` block at the foot of the file is
   the R-112 footprint ritual, compile-failing and total: it pins the
   exact axiom footprint of every theorem declaration in this file,
   and every footprint is a subset of `propext`, `Classical.choice`,
   `Quot.sound`. The Debug and Hash externals stay axioms, and the
   guards prove no theorem reaches them. -/
import ScalarSaturation
import Span.Funs
import Mathlib.Order.Interval.Finset.Nat

open Aeneas Aeneas.Std Result
open MinervaExtract (NonZeroModel)

namespace span

/-- The nonzero word the extracted span carries. -/
abbrev NZ : Type :=
  core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

/-- The instance every extracted call site resolves to. -/
abbrev ZP := U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner

namespace Span

/-! ## The natural view -/

/-- The first counter of the run. -/
def lo (s : Span) : ℕ := s.start.val.val

/-- The last counter of the run. -/
def hi (s : Span) : ℕ := s.«end».val.val

/-- The constructor invariant `start <= end`, on the natural view. Every
    `Span` the Rust constructor mints satisfies it; the extracted record
    does not carry the proof, so theorems that need it take it as a
    hypothesis. -/
def Valid (s : Span) : Prop := lo s ≤ hi s

/-- The denotation: the set of counters the run names. -/
def dots (s : Span) : Finset ℕ := Finset.Icc (lo s) (hi s)

/-- The code's merge guard, spelled on naturals: the runs overlap or
    abut, in either order. -/
def Touches (a b : Span) : Prop := lo a ≤ hi b + 1 ∧ lo b ≤ hi a + 1

instance : DecidablePred (Valid ·) := fun s => by unfold Valid; infer_instance

instance (a b : Span) : Decidable (Touches a b) := by
  unfold Touches; infer_instance

/-! ## Small facts about the carriers -/

/-- A `U64` is determined by its natural view. -/
theorem u64_ext {a b : Std.U64} (h : a.val = b.val) : a = b :=
  UScalar.val_eq_imp a b h

/-- A nonzero word is determined by its natural view. -/
theorem nz_ext {x y : NZ} (h : x.val.val = y.val.val) : x = y :=
  Subtype.ext (u64_ext h)

/-- The niche: a nonzero word is never zero. -/
theorem nz_pos (x : NZ) : 1 ≤ x.val.val := Nat.one_le_iff_ne_zero.mpr x.property

/-- The word ceiling. -/
theorem nz_lt (x : NZ) : x.val.val < 2 ^ 64 := x.val.hBounds

/-- A span is determined by its station and its natural view. -/
theorem span_ext {x y : Span} (h1 : x.station = y.station)
    (h2 : lo x = lo y) (h3 : hi x = hi y) : x = y := by
  have ha : x.start = y.start := nz_ext h2
  have hb : x.«end» = y.«end» := nz_ext h3
  cases x
  cases y
  simp_all

/-! ## External-model algebra

The hand model is the extraction's trusted boundary; Span/Model.lean
records the discipline. These lemmas pin its algebra: the round trips
and every comparison's agreement with the natural-number order through
`denote`. They check the model against its stated intent;
correspondence with core's unextracted Rust bodies is by inspection,
not mechanization. -/

/-- `get` after `new`: the constructor stores exactly its input. -/
theorem model_new_get {t : Std.U64} {x : NZ}
    (h : (nonZeroModelU64.mk? t : Option NZ) = some x) : x.val = t := by
  have h' : (if h0 : t.val = 0 then (none : Option NZ)
      else some ⟨t, h0⟩) = some x := h
  split at h'
  · cases h'
  · cases h'; rfl

/-- `new` refuses exactly zero. -/
theorem model_new_none {t : Std.U64} :
    (nonZeroModelU64.mk? t : Option NZ) = none ↔ t.val = 0 := by
  show (if h0 : t.val = 0 then (none : Option NZ)
      else some ⟨t, h0⟩) = none ↔ t.val = 0
  split <;> simp_all

/-- `new` after `get`: the round trip is the identity. -/
theorem model_get_new (x : NZ) :
    (nonZeroModelU64.mk? x.val : Option NZ) = some x := by
  show (if h0 : x.val.val = 0 then (none : Option NZ)
      else some ⟨x.val, h0⟩) = some x
  split
  · exact absurd ‹x.val.val = 0› x.property
  · rfl

/-- `min` computes the natural minimum. -/
theorem model_min_val (a b : NZ) :
    (nonZeroModelU64.min a b : NZ).val.val = min a.val.val b.val.val := by
  show (if a.val.val ≤ b.val.val then a else b).val.val = _
  split <;> omega

/-- `max` computes the natural maximum. -/
theorem model_max_val (a b : NZ) :
    (nonZeroModelU64.max a b : NZ).val.val = max a.val.val b.val.val := by
  show (if b.val.val < a.val.val then a else b).val.val = _
  split <;> omega

/-- `ble` agrees with the natural order. -/
theorem model_ble_iff (a b : NZ) :
    (nonZeroModelU64.ble a b : Bool) = true ↔ a.val.val ≤ b.val.val := by
  show decide (a.val.val ≤ b.val.val) = true ↔ _
  rw [decide_eq_true_eq]

/-- `bgt` agrees with the strict natural order. -/
theorem model_bgt_iff (a b : NZ) :
    (nonZeroModelU64.bgt a b : Bool) = true ↔ b.val.val < a.val.val := by
  show decide (b.val.val < a.val.val) = true ↔ _
  rw [decide_eq_true_eq]

/-- `beq` agrees with natural equality, and so with word equality. -/
theorem model_beq_iff (a b : NZ) :
    (nonZeroModelU64.beq a b : Bool) = true ↔ a = b := by
  show decide (a.val.val = b.val.val) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨nz_ext, fun h => by rw [h]⟩

/-- `cmp` is the natural three-way comparison, spelled closed. -/
theorem model_cmp_spec (a b : NZ) :
    (nonZeroModelU64.cmp a b : Ordering) =
      if a.val.val < b.val.val then .lt
      else if a.val.val = b.val.val then .eq
      else .gt := rfl

/-! ## Reduction lemmas for the extracted call sites -/

@[simp] theorem get_eq (x : NZ) :
    core.num.nonzero.NonZero.get ZP x = ok x.val := rfl

@[simp] theorem le_eq (inst : core.cmp.PartialOrd Std.U64 Std.U64) (a b : NZ) :
    core.num.nonzero.NonZero.Insts.CoreCmpPartialOrdNonZero.le ZP inst a b =
      ok (decide (a.val.val ≤ b.val.val)) := rfl

@[simp] theorem gt_eq (inst : core.cmp.PartialOrd Std.U64 Std.U64) (a b : NZ) :
    core.num.nonzero.NonZero.Insts.CoreCmpPartialOrdNonZero.gt ZP inst a b =
      ok (decide (b.val.val < a.val.val)) := rfl

@[simp] theorem min_eq (inst : core.cmp.Ord Std.U64) (a b : NZ) :
    core.num.nonzero.NonZero.Insts.CoreCmpOrd.min ZP inst a b =
      ok (if a.val.val ≤ b.val.val then a else b) := rfl

@[simp] theorem max_eq (inst : core.cmp.Ord Std.U64) (a b : NZ) :
    core.num.nonzero.NonZero.Insts.CoreCmpOrd.max ZP inst a b =
      ok (if b.val.val < a.val.val then a else b) := rfl

@[simp] theorem new_eq (t : Std.U64) :
    core.num.nonzero.NonZero.new (Clause0_NonZeroInner :=
      core.num.niche_types.NonZeroU64Inner) ZP t =
      ok (nonZeroModelU64.mk? t) := rfl

@[simp] theorem then_some_eq {T : Type} (b : Bool) (x : T) :
    core.bool.Bool.then_some b x = ok (if b then some x else none) := rfl

/-! ## Characterization: `coalesce` -/

/-- The union span the merge branch builds. -/
def unionSpan (a b : Span) : Span :=
  { station := a.station
    start := if a.start.val.val ≤ b.start.val.val then a.start else b.start
    «end» := if b.«end».val.val < a.«end».val.val then a.«end» else b.«end» }

theorem unionSpan_lo (a b : Span) :
    lo (unionSpan a b) = min (lo a) (lo b) := by
  simp only [unionSpan, lo]
  split <;> omega

theorem unionSpan_hi (a b : Span) :
    hi (unionSpan a b) = max (hi a) (hi b) := by
  simp only [unionSpan, hi]
  split <;> omega

theorem unionSpan_station (a b : Span) :
    (unionSpan a b).station = a.station := rfl

/-- The one equation `coalesce` satisfies: merge exactly on the touching
    same-station case, and hand both inputs back otherwise. The generated
    model returns `ok` on every input, valid or not. -/
theorem coalesce_eq (a b : Span) :
    Span.coalesce a b =
      ok (if a.station = b.station ∧ Touches a b
          then .Ok (unionSpan a b)
          else .Err (a, b)) := by
  have hcl1 := nz_lt a.start
  have hcl2 := nz_lt b.start
  have hs1 :=
    MinervaExtract.ScalarSaturation.u64_saturating_add_one_val b.«end».val
  have hs2 :=
    MinervaExtract.ScalarSaturation.u64_saturating_add_one_val a.«end».val
  unfold Span.coalesce
  by_cases hst : a.station = b.station
  · have hbne : (a.station != b.station) = false := by
      simp [hst]
    simp only [hbne, Bool.false_eq_true, if_false, get_eq,
      bind_tc_ok, lift, min_eq, max_eq]
    by_cases h1 : lo a ≤ hi b + 1
    · have h1' : a.start.val ≤ core.num.U64.saturating_add b.«end».val 1#u64 := by
        rw [UScalar.le_equiv, hs1]
        unfold lo hi at h1
        omega
      rw [if_pos h1']
      simp only [bind_tc_ok]
      by_cases h2 : lo b ≤ hi a + 1
      · have h2' : (decide (b.start.val ≤
            core.num.U64.saturating_add a.«end».val 1#u64)) = true := by
          rw [decide_eq_true_eq, UScalar.le_equiv, hs2]
          simp only [lo, hi] at h2
          omega
        have ht : a.station = b.station ∧ Touches a b := ⟨hst, h1, h2⟩
        rw [if_pos h2', if_pos ht]
        rfl
      · have h2' : (decide (b.start.val ≤
            core.num.U64.saturating_add a.«end».val 1#u64)) = false := by
          rw [decide_eq_false_iff_not, UScalar.le_equiv, hs2]
          simp only [lo, hi] at h2
          omega
        have ht : ¬ (a.station = b.station ∧ Touches a b) := by
          rintro ⟨-, -, hx⟩; exact h2 hx
        rw [h2']
        simp only [Bool.false_eq_true, if_false]
        rw [if_neg ht]
    · have h1' : ¬ a.start.val ≤
          core.num.U64.saturating_add b.«end».val 1#u64 := by
        rw [UScalar.le_equiv, hs1]
        simp only [lo, hi] at h1
        omega
      rw [if_neg h1']
      simp only [bind_tc_ok, Bool.false_eq_true, if_false]
      have ht : ¬ (a.station = b.station ∧ Touches a b) := by
        rintro ⟨-, hx, -⟩; exact h1 hx
      rw [if_neg ht]
  · have hne : (a.station != b.station) = true := by
      simpa [bne_iff_ne] using hst
    rw [hne]
    simp only [if_true]
    rw [if_neg (by rintro ⟨hx, -⟩; exact hst hx)]

/-- `coalesce` always returns `ok` in the extracted Aeneas model. -/
theorem coalesce_total (a b : Span) : ∃ r, Span.coalesce a b = ok r :=
  ⟨_, coalesce_eq a b⟩

/-! ## Denotation: `coalesce` is interval union -/

/-- The merge case, denotationally: the result names exactly the union
    of the two runs' counters, on the shared station. This is the
    abstract law the Rust docstring states in prose. -/
theorem coalesce_dots {a b m : Span} (ha : Valid a) (hb : Valid b)
    (h : Span.coalesce a b = ok (.Ok m)) :
    Valid m ∧ m.station = a.station ∧ dots m = dots a ∪ dots b := by
  rw [coalesce_eq] at h
  split at h
  · rename_i hc
    obtain ⟨hst, ht⟩ := hc
    cases h
    refine ⟨?_, unionSpan_station a b, ?_⟩
    · simp only [Valid] at ha hb ⊢
      rw [unionSpan_lo, unionSpan_hi]
      omega
    · ext c
      simp only [dots, unionSpan_lo, unionSpan_hi, Finset.mem_union,
        Finset.mem_Icc]
      simp only [Valid] at ha hb
      simp only [Touches] at ht
      omega
  · cases h

/-- The refusal case loses nothing: both inputs come back unchanged. -/
theorem coalesce_err {a b p q : Span}
    (h : Span.coalesce a b = ok (.Err (p, q))) : p = a ∧ q = b := by
  rw [coalesce_eq] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-! ## Algebra: commutativity and associativity -/

/-- Merge commutes: either order names the same union span. The tie
    cases hold because equal natural views force equal words. -/
theorem coalesce_comm_ok {a b m : Span}
    (h : Span.coalesce a b = ok (.Ok m)) :
    Span.coalesce b a = ok (.Ok m) := by
  rw [coalesce_eq] at h ⊢
  split at h
  · rename_i hc
    obtain ⟨hst, ht⟩ := hc
    cases h
    have hc' : b.station = a.station ∧ Touches b a :=
      ⟨hst.symm, ht.2, ht.1⟩
    rw [if_pos hc']
    have : unionSpan b a = unionSpan a b := by
      apply span_ext
      · rw [unionSpan_station, unionSpan_station, hst]
      · rw [unionSpan_lo, unionSpan_lo]; omega
      · rw [unionSpan_hi, unionSpan_hi]; omega
    rw [this]
  · cases h

/-- The refusal commutes too, with the pair swapped. -/
theorem coalesce_comm_err {a b : Span}
    (h : Span.coalesce a b = ok (.Err (a, b))) :
    Span.coalesce b a = ok (.Err (b, a)) := by
  rw [coalesce_eq] at h ⊢
  split at h
  · cases h
  · rename_i hc
    rw [if_neg]
    rintro ⟨hst, ht⟩
    exact hc ⟨hst.symm, ht.2, ht.1⟩

/-- Merge is associative where both groupings are defined. Stronger than
    the sampled Rust law: when the two adjacent merges are defined, both
    groupings are defined and name the same union, and not even the
    middle run's validity is needed. -/
theorem coalesce_assoc {a b c ab bc : Span}
    (hab : Span.coalesce a b = ok (.Ok ab))
    (hbc : Span.coalesce b c = ok (.Ok bc)) :
    ∃ m, Span.coalesce ab c = ok (.Ok m) ∧
         Span.coalesce a bc = ok (.Ok m) := by
  rw [coalesce_eq] at hab hbc
  split at hab
  case isFalse => cases hab
  split at hbc
  case isFalse => cases hbc
  rename_i hcab hcbc
  obtain ⟨hst1, ht1a, ht1b⟩ := hcab
  obtain ⟨hst2, ht2a, ht2b⟩ := hcbc
  cases hab
  cases hbc
  refine ⟨unionSpan (unionSpan a b) c, ?_, ?_⟩
  · rw [coalesce_eq, if_pos]
    refine ⟨?_, ?_, ?_⟩
    · rw [unionSpan_station]; exact hst1.trans hst2
    · simp only [unionSpan_lo]; omega
    · simp only [unionSpan_hi]; omega
  · rw [coalesce_eq, if_pos]
    · have : unionSpan a (unionSpan b c) = unionSpan (unionSpan a b) c := by
        apply span_ext
        · rw [unionSpan_station, unionSpan_station, unionSpan_station]
        · rw [unionSpan_lo, unionSpan_lo, unionSpan_lo, unionSpan_lo]
          omega
        · rw [unionSpan_hi, unionSpan_hi, unionSpan_hi, unionSpan_hi]
          omega
      rw [this]
    · refine ⟨?_, ?_, ?_⟩
      · rw [unionSpan_station]; exact hst1
      · simp only [unionSpan_hi]; omega
      · simp only [unionSpan_lo]; omega

/-! ## Characterization and denotation: `split_at` -/

/-- A cut outside the run does not split: the whole run comes back as
    the head. -/
theorem split_at_outside {s : Span} {q : NZ}
    (h : q.val.val ≤ lo s ∨ hi s < q.val.val) :
    Span.split_at s q = ok (s, none) := by
  unfold Span.split_at
  simp only [le_eq, bind_tc_ok, gt_eq]
  rcases h with h | h
  · rw [if_pos (by rw [decide_eq_true_eq]; simp only [lo] at h; omega)]
  · by_cases h1 : q.val.val ≤ s.start.val.val
    · rw [if_pos (by rw [decide_eq_true_eq]; omega)]
    · rw [if_neg (by rw [Bool.not_eq_true, decide_eq_false_iff_not]; omega)]
      rw [if_pos (by rw [decide_eq_true_eq]; simp only [hi] at h; omega)]

/-- A cut inside the run splits it into the head below the cut and the
    tail from the cut, both on the run's station. The `U64` subtraction
    cannot underflow: the cut exceeds `lo s`, and `lo s` is nonzero by
    the niche. -/
theorem split_at_inside {s : Span} {q : NZ}
    (h1 : lo s < q.val.val) (h2 : q.val.val ≤ hi s) :
    ∃ head tail,
      Span.split_at s q = ok (head, some tail) ∧
      head.station = s.station ∧ tail.station = s.station ∧
      lo head = lo s ∧ hi head = q.val.val - 1 ∧
      lo tail = q.val.val ∧ hi tail = hi s := by
  have hpos := nz_pos s.start
  have h1v : (1#u64).val = 1 := by simp
  unfold Span.split_at
  simp only [le_eq, bind_tc_ok, gt_eq, get_eq]
  have hg1 : ¬ (decide (q.val.val ≤ s.start.val.val)) = true := by
    rw [Bool.not_eq_true, decide_eq_false_iff_not]
    simp only [lo] at h1
    omega
  rw [if_neg hg1]
  have hg2 : ¬ (decide (s.«end».val.val < q.val.val)) = true := by
    rw [Bool.not_eq_true, decide_eq_false_iff_not]
    simp only [hi] at h2
    omega
  rw [if_neg hg2]
  have hsub := UScalar.sub_equiv q.val 1#u64
  split at hsub
  · rename_i z hz
    rw [hz]
    simp only [bind_tc_ok, new_eq]
    obtain ⟨-, hzv, -⟩ := hsub
    rw [h1v] at hzv
    have hzero : ¬ z.val = 0 := by simp only [lo] at h1; omega
    have hsome : (nonZeroModelU64.mk? z : Option NZ) = some ⟨z, hzero⟩ := by
      show (if h0 : z.val = 0 then (none : Option NZ)
          else some ⟨z, h0⟩) = _
      split
      · exact absurd ‹z.val = 0› hzero
      · rfl
    rw [hsome]
    simp only [core.option.Option.unwrap_or, lift, bind_tc_ok]
    refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    simp only [hi]
    omega
  · exfalso
    rw [h1v] at hsub
    have := nz_pos q
    omega
  · exact hsub.elim

/-- `split_at` always returns `ok` in the extracted Aeneas model because
    the cut word is nonzero by the niche. -/
theorem split_at_total (s : Span) (q : NZ) :
    ∃ r, Span.split_at s q = ok r := by
  by_cases h : q.val.val ≤ lo s ∨ hi s < q.val.val
  · exact ⟨_, split_at_outside h⟩
  · obtain ⟨head, tail, heq, -⟩ :=
      split_at_inside (s := s) (q := q) (by omega) (by omega)
    exact ⟨_, heq⟩

/-- The inside split is a disjoint partition of the run's counters. The
    inside-cut bounds already force the run's validity, so it is not a
    hypothesis. -/
theorem split_at_partition {s : Span} {q : NZ} {head tail : Span}
    (h1 : lo s < q.val.val) (h2 : q.val.val ≤ hi s)
    (h : Span.split_at s q = ok (head, some tail)) :
    dots head ∪ dots tail = dots s ∧ Disjoint (dots head) (dots tail) := by
  obtain ⟨hd, tl, heq, hds, hts, hdl, hdh, htl, hth⟩ :=
    split_at_inside h1 h2
  rw [heq] at h
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  constructor
  · ext c
    simp only [dots, Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro c hc hc2
    simp only [dots, Finset.mem_Icc] at hc hc2
    omega

/-- Splitting and coalescing is the identity: the two pieces of an
    inside cut merge back to the original span. The Rust suite samples
    this law; here it holds for every span and cut. -/
theorem split_then_coalesce {s : Span} {q : NZ} {head tail : Span}
    (h1 : lo s < q.val.val) (h2 : q.val.val ≤ hi s)
    (h : Span.split_at s q = ok (head, some tail)) :
    Span.coalesce head tail = ok (.Ok s) := by
  obtain ⟨hd, tl, heq, hds, hts, hdl, hdh, htl, hth⟩ :=
    split_at_inside h1 h2
  rw [heq] at h
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [coalesce_eq, if_pos]
  · have : unionSpan hd tl = s := by
      apply span_ext
      · rw [unionSpan_station, hds]
      · rw [unionSpan_lo]; omega
      · rw [unionSpan_hi]
        omega
    rw [this]
  · refine ⟨?_, ?_, ?_⟩
    · exact hds.trans hts.symm
    · omega
    · omega

/-! ## Characterization: `new`, `contains`, `abuts`, `len` -/

/-- The constructor: `some` exactly on `start <= end`, and the minted
    span carries exactly the inputs. Total on every input. -/
theorem new_eq_spec (st : Std.U32) (a b : NZ) :
    Span.new st a b =
      ok (if a.val.val ≤ b.val.val
          then some { station := st, start := a, «end» := b }
          else none) := by
  unfold Span.new
  simp only [le_eq, bind_tc_ok, then_some_eq]
  by_cases h : a.val.val ≤ b.val.val
  · rw [if_pos (by rw [decide_eq_true_eq]; exact h), if_pos h]
  · rw [if_neg (by rw [Bool.not_eq_true, decide_eq_false_iff_not]; exact h),
      if_neg h]

/-- Containment agrees with the range arithmetic on the natural view,
    and never holds across stations. Total on every input. -/
theorem contains_spec (s : Span) (st : Std.U32) (d : NZ) :
    ∃ r, Span.contains s st d = ok r ∧
      (r = true ↔ st = s.station ∧ lo s ≤ d.val.val ∧ d.val.val ≤ hi s) := by
  unfold Span.contains
  simp only [get_eq, bind_tc_ok]
  by_cases hst : st = s.station
  · rw [if_pos hst]
    by_cases hle : s.start.val ≤ d.val
    · rw [if_pos hle]
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.le_equiv] at hle
      rw [decide_eq_true_eq, UScalar.le_equiv]
      simp only [lo, hi]
      exact ⟨fun h => ⟨hst, hle, h⟩, fun hx => hx.2.2⟩
    · rw [if_neg hle]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rw [UScalar.le_equiv] at hle
      rintro ⟨-, hx, -⟩
      simp only [lo] at hx
      exact hle hx
  · rw [if_neg hst]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hx, -⟩
    exact hst hx

/-- Adjacency, with the ceiling edge on its face: the probe saturates,
    so a run ending at the word ceiling reports a run starting there as
    adjacent even though it overlaps. The shipped rustdoc records this
    edge; this equation states the exact boundary. Only `coalesce` and
    the test suite consume `abuts`, and `coalesce` treats overlap and
    adjacency uniformly, so no shipped behavior turns on the edge.
    Total on every input. -/
theorem abuts_spec (a b : Span) :
    ∃ r, Span.abuts a b = ok r ∧
      (r = true ↔
        a.station = b.station ∧
          min (2 ^ 64 - 1) (hi a + 1) = lo b) := by
  unfold Span.abuts
  simp only [get_eq, bind_tc_ok, lift]
  by_cases hst : a.station = b.station
  · rw [if_pos hst]
    refine ⟨_, rfl, ?_⟩
    have hsat :=
      MinervaExtract.ScalarSaturation.u64_saturating_add_one_val a.«end».val
    rw [decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨hst, ?_⟩
      have := congrArg UScalar.val h
      simp only [lo, hi]
      omega
    · rintro ⟨-, h⟩
      apply u64_ext
      simp only [lo, hi] at h
      omega
  · rw [if_neg hst]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hx, -⟩
    exact hst hx

/-- Length is cardinality: on a valid span the extracted code returns
    exactly the number of named counters as `ok`. The proof
    needs both type disciplines: validity guards the subtraction, and
    the niche guards the increment against the word ceiling. -/
theorem len_spec {s : Span} (hs : Valid s) :
    ∃ l, Span.len s = ok l ∧ l.val = (dots s).card := by
  unfold Span.len
  simp only [get_eq, bind_tc_ok]
  have hpos := nz_pos s.start
  have hlt := nz_lt s.«end»
  simp only [Valid, lo, hi] at hs
  have hsub := UScalar.sub_equiv s.«end».val s.start.val
  split at hsub
  · rename_i z hz
    rw [hz]
    simp only [bind_tc_ok]
    obtain ⟨-, hzv, -⟩ := hsub
    have hadd := UScalar.add_equiv z 1#u64
    have h1v : (1#u64).val = 1 := by simp
    split at hadd
    · rename_i w hw
      rw [hw]
      refine ⟨w, rfl, ?_⟩
      obtain ⟨-, hwv, -⟩ := hadd
      simp only [dots, Nat.card_Icc, lo, hi]
      omega
    · exfalso
      simp only [UScalar.inBounds, UScalarTy.numBits] at hadd
      rw [h1v] at hadd
      omega
    · exact hadd.elim
  · exfalso
    omega
  · exact hsub.elim

end Span
end span

/-! ## The axiom footprint ritual (R-112)

The guards below pin the exact axiom footprint of every theorem
declaration in this file, and they fail the build on any drift. Every
footprint is a subset of the three sanctioned axioms. The Debug and
Hash externals stay axiomatized; these guards prove no theorem's call
graph reaches them. -/

/-- info: 'span.Span.u64_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.u64_ext

/-- info: 'span.Span.nz_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.nz_ext

/-- info: 'span.Span.nz_pos' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.nz_pos

/-- info: 'span.Span.nz_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.nz_lt

/-- info: 'span.Span.span_ext' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.span_ext

/-- info: 'span.Span.model_new_get' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.model_new_get

/-- info: 'span.Span.model_new_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.model_new_none

/-- info: 'span.Span.model_get_new' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.model_get_new

/-- info: 'span.Span.model_min_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms span.Span.model_min_val

/-- info: 'span.Span.model_max_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms span.Span.model_max_val

/-- info: 'span.Span.model_ble_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.model_ble_iff

/-- info: 'span.Span.model_bgt_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.model_bgt_iff

/-- info: 'span.Span.model_beq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.model_beq_iff

/-- info: 'span.Span.unionSpan_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms span.Span.unionSpan_lo

/-- info: 'span.Span.unionSpan_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms span.Span.unionSpan_hi

/-- info: 'span.Span.coalesce_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_eq

/-- info: 'span.Span.coalesce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_total

/-- info: 'span.Span.coalesce_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_dots

/-- info: 'span.Span.coalesce_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_err

/-- info: 'span.Span.coalesce_comm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_comm_ok

/-- info: 'span.Span.coalesce_comm_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_comm_err

/-- info: 'span.Span.coalesce_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.coalesce_assoc

/-- info: 'span.Span.split_at_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.split_at_outside

/-- info: 'span.Span.split_at_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.split_at_inside

/-- info: 'span.Span.split_at_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.split_at_total

/-- info: 'span.Span.split_at_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.split_at_partition

/-- info: 'span.Span.split_then_coalesce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.split_then_coalesce

/-- info: 'span.Span.len_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.len_spec

/-- info: 'span.Span.new_eq_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms span.Span.new_eq_spec

/-- info: 'span.Span.contains_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms span.Span.contains_spec

/-- info: 'span.Span.abuts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span.Span.abuts_spec

/-- info: 'span.Span.model_cmp_spec' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.model_cmp_spec

/-- info: 'span.Span.get_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.get_eq

/-- info: 'span.Span.le_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.le_eq

/-- info: 'span.Span.gt_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.gt_eq

/-- info: 'span.Span.min_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.min_eq

/-- info: 'span.Span.max_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.max_eq

/-- info: 'span.Span.new_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.new_eq

/-- info: 'span.Span.then_some_eq' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.then_some_eq

/-- info: 'span.Span.unionSpan_station' does not depend on any axioms -/
#guard_msgs in #print axioms span.Span.unionSpan_station

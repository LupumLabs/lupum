import Minerva.Transition.PricedWordSummary
import Minerva.Transition.ReplayAffineLowerBound
import Std.Data.HashMap.Lemmas

set_option autoImplicit false

/-! # Affine interpretation of checked priced words

Finite max-plus products supply the returning vector and the all-row
exposure. The support image and terminal mask only inspect presence.
-/

namespace Minerva.Transition.PricedLapInterpretation

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory
open PricedWordSummary
open ReplayAffineLowerBound hiding Probe State

abbrev AffineState := ReplayAffineLowerBound.State
abbrev AffineProbe := ReplayAffineLowerBound.Probe

universe i j
variable {I : Interface.{i}} {p : Pricing I} {v u : I.View}

private theorem maxSome (xs : List Nat) : xs.max?.isSome = true ↔ ∃ k, k ∈ xs := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact ⟨k, List.max?_mem hk⟩
  · rintro ⟨k, hk⟩
    exact List.isSome_max?_of_mem hk

private theorem maxBound (xs : List Nat) (b : Nat) :
    xs.max? ≤ some b ↔ ∀ k ∈ xs, k ≤ b := by
  cases h : xs.max? with
  | none =>
    have empty := List.max?_eq_none_iff.1 h
    simp [empty]
  | some k =>
    obtain ⟨mem, bound⟩ := List.max?_eq_some_iff.1 h
    exact ⟨fun le j hj => (bound j hj).trans (Option.some_le_some.1 le),
      fun all => Option.some_le_some.2 (all k mem)⟩

private theorem maxPair (x y : Peak) : (x.toList ++ y.toList).max? = max x y := by
  cases x <;> cases y <;> simp [List.max?_cons]

private theorem optionBound (x : Peak) (b : Nat) :
    x.all (fun k => decide (k ≤ b)) = true ↔ x ≤ some b := by
  cases x <;> simp

private theorem optionMaxBound (x y : Peak) (b : Nat) :
    max x y ≤ some b ↔ x ≤ some b ∧ y ≤ some b := by
  cases x <;> cases y <;> simp

private theorem feeMax (x y : Peak) (d : Nat) :
    fee d (max x y) = max (fee d x) (fee d y) := by
  cases x <;> cases y <;> simp [fee]

private theorem listShift (xs : List Nat) (d : Nat) :
    (xs.map (· + d)).max? = fee d xs.max? := by
  cases h : xs.max? with
  | none =>
    have empty := List.max?_eq_none_iff.1 h
    simp [fee, empty]
  | some k =>
    obtain ⟨member, greatest⟩ := List.max?_eq_some_iff.1 h
    refine List.max?_eq_some_iff.2 ⟨List.mem_map_of_mem member, ?_⟩
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hn
    exact Nat.add_le_add_right (greatest m hm) d

private theorem totals_mem {S : Type j} (xs : List S) (x y : Vector S) (k : Nat) :
    k ∈ weightedTotals xs x y ↔
      ∃ s a b, s ∈ xs ∧ x s = some a ∧ y s = some b ∧ k = a + b := by
  simp only [weightedTotals, List.mem_flatMap, Option.mem_toList, List.mem_map]
  aesop

private theorem totalsShift {S : Type j} (xs : List S) (x y : Vector S) (d : Nat) :
    weightedTotals xs (shift d x) y = (weightedTotals xs x y).map (· + d) := by
  simp only [weightedTotals, List.map_flatMap]
  apply congrArg (fun f => xs.flatMap f)
  funext s
  cases hx : x s <;> cases hy : y s <;> simp [shift, fee, hx, Nat.add_right_comm]

private def weighted {S : Type j} (xs : List S) (x y : Vector S) : Peak :=
  (weightedTotals xs x y).max?

private theorem weightedShift {S : Type j} (xs : List S) (x y : Vector S) (d : Nat) :
    weighted xs (shift d x) y = fee d (weighted xs x y) := by
  rw [weighted, totalsShift, listShift]
  rfl

private theorem weightedSupport {S : Type j} (xs : List S) (complete : ∀ s, s ∈ xs)
    (x y : Vector S) : (weighted xs x y).isSome = true ↔ ∃ s, support x s ∧ support y s := by
  rw [weighted, maxSome]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨s, a, b, _, ha, hb, _⟩ := (totals_mem ..).1 hk
    exact ⟨s, by simp [support, ha], by simp [support, hb]⟩
  · rintro ⟨s, ha, hb⟩
    obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hb
    exact ⟨a+b, (totals_mem ..).2 ⟨s, a, b, complete s, ea, eb, rfl⟩⟩

variable [Keys I]

@[macro_inline] private def advance (T : Table p) (A : Summary I v u) (x : Vector (I.State v)) :
    Vector (I.State u) := A.advance T x

private def hazard (T : Table p) (A : Summary I v u) (x : Vector (I.State v)) : Peak :=
  weighted (T.states v) x A.exposed

private def push (A : Summary I v u) (S : I.State v → Prop) (t : I.State u) : Prop :=
  ∃ s, S s ∧ (A.returns s t).isSome

private def emit (reasons : I.State v → List I.Terminal) (S : I.State v → Prop)
    (z : I.Terminal) : Prop := ∃ s, S s ∧ z ∈ reasons s

private theorem advanceShift (T : Table p) (A : Summary I v u) (d : Nat) (x : Vector (I.State v)) :
    advance T A (shift d x) = shift d (advance T A x) := by
  simp only [advance, Summary.advance_eq]
  exact funext fun t => weightedShift (T.states v) x (fun s => A.returns s t) d

private theorem pushExact (T : Table p) (A : Summary I v u) (x : Vector (I.State v)) :
    support (advance T A x) = push A (support x) := by
  simp only [advance, Summary.advance_eq]
  exact funext fun t => propext (weightedSupport (T.states v) T.allStates x (fun s => A.returns s t))

/-- The supported affine lap uses the full materialized effect of a same-view word. -/
def supportedLap (T : Table p) (A : Summary I v v) : SupportedLap (I.State v) I.Terminal where
  advance := advance T A
  hazard := hazard T A
  emit := emit A.reasons
  advance_shift := advanceShift T A
  hazard_shift := fun d x => weightedShift (T.states v) x A.exposed d
  push := push A
  push_exact := pushExact T A

def wordLap (T : Table p) (W : Word I v v) : SupportedLap (I.State v) I.Terminal :=
  supportedLap T (W.summarize T)

omit [Keys I] in
def affineState (X : Snapshot I v) : AffineState (I.State v) I.Terminal :=
  ⟨X.peaks, X.exposure, fun z => X.seen z = true⟩

private def applyAffine (T : Table p) (A : Summary I v u) (s : AffineState (I.State v) I.Terminal) :
    AffineState (I.State u) I.Terminal :=
  ⟨advance T A s.active, max s.exposure (hazard T A s.active),
    fun z => s.seen z ∨ emit A.reasons (support s.active) z⟩

private theorem addReasonExact (T : Table p) (X : Snapshot I v)
    (reasons : I.State v → List I.Terminal) (z : I.Terminal) :
    addReason T X reasons z = true ↔ X.seen z = true ∨ emit reasons (support X.peaks) z := by
  simp only [addReason, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, emit, support]
  apply or_congr_right
  exact ⟨fun ⟨s, _, h, hz⟩ => ⟨s, h, hz⟩, fun ⟨s, h, hz⟩ => ⟨s, T.allStates s, h, hz⟩⟩

omit [Keys I] in
private theorem addExposureExact (T : Table p) (X : Snapshot I v) (exposure : I.State v → Peak) :
    addExposure T X exposure = max X.exposure (weighted (T.states v) X.peaks exposure) :=
  maxPair ..

private theorem applyAffineExact (T : Table p) (A : Summary I v u) (X : Snapshot I v) :
    affineState (A.apply T X) = applyAffine T A (affineState X) := by
  simp only [affineState, Summary.apply, applyAffine, AffineState, ReplayAffineLowerBound.State.mk.injEq]
  exact ⟨rfl, addExposureExact T X _, funext fun z => propext (addReasonExact T X _ z)⟩

theorem supportedLap_step (T : Table p) (A : Summary I v v) (X : Snapshot I v) :
    (supportedLap T A).step (affineState X) = affineState (A.apply T X) :=
  (applyAffineExact T A X).symm

/-- Relate a residual to the affine state of its exact runtime snapshot. -/
def Related (b : Nat) (F : Residual I v) (s : AffineState (I.State v) I.Terminal) : Prop :=
  ∃ X : Snapshot I v, X.Correct b F ∧ affineState X = s

omit [Keys I] in
theorem root_related (T : Table p) {x : I.State v → Option Nat} {H : History I v}
    (h : Maxima H x) (b : Nat) :
    Related b (includeInitial (FixedCapHistory.root H) b) (affineState (Snapshot.root T x)) :=
  ⟨_, root_correct T h b, rfl⟩

theorem wordLap_exact (T : Table p) (W : Word I v v) (b : Nat)
    {F : Residual I v} {s : AffineState (I.State v) I.Terminal} (h : Related b F s) :
    ∃ G, Related b G ((wordLap T W).step s) ∧
      ∀ q : Query I v, (W.query q).Holds p b F ↔ q.Holds p b G := by
  obtain ⟨X, hX, rfl⟩ := h
  exact ⟨(W.effect p).apply b F,
    ⟨_, Summary.apply_correct T (W.summarize_correct T) hX, (supportedLap_step ..).symm⟩,
    fun q => W.query_holds b q F⟩

private theorem optionMaxAssoc (x y z : Peak) : max (max x y) z = max x (max y z) := by
  cases x <;> cases y <;> cases z <;> simp [max_assoc]

omit [Keys I] in
private theorem activeBound (T : Table p) (x : Vector (I.State v)) (b : Nat) :
    weighted (T.states v) x (fun _ => some 0) ≤ some b ↔
      (T.states v).all (fun s => (x s).all fun k => decide (k ≤ b)) = true := by
  simp only [weighted, maxBound, totals_mem, List.all_eq_true, Option.all_eq_true, decide_eq_true_eq]
  constructor
  · intro all s hs k hk
    exact all k ⟨s, k, 0, hs, hk, rfl, (Nat.add_zero _).symm⟩
  · rintro all _ ⟨s, k, j, hs, hk, equal, rfl⟩
    cases equal
    exact all s hs k hk

private def localProbe (T : Table p) : Probe I v → AffineProbe (I.State v) I.Terminal
  | .live => .live fun S => ∃ s, S s
  | .seen z => .source z fun _ _ => False
  | .sourceAt a z => .source z (emit (commandReasons T a))
  | .within => .cap (fun x => weighted (T.states v) x (fun _ => some 0))
      (fun d x => weightedShift (T.states v) x (fun _ => some 0) d)
  | .withinAfter a => .cap (fun x => weighted (T.states v) x (commandExposure T a))
      (fun d x => weightedShift (T.states v) x (commandExposure T a) d)

private theorem localExact (T : Table p) (X : Snapshot I v) (b : Nat) (q : Probe I v) :
    q.eval T X b = true ↔ (localProbe T q).holds b (affineState X) := by
  cases q with
  | live =>
    simp only [Probe.eval, List.any_eq_true, localProbe, ReplayAffineLowerBound.Probe.holds,
      affineState, support]
    exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, T.allStates s, h⟩⟩
  | seen z =>
    change X.seen z = true ↔ X.seen z = true ∨ False
    exact ⟨Or.inl, fun h => h.elim id False.elim⟩
  | sourceAt a z => exact addReasonExact T X (commandReasons T a) z
  | within =>
    change (_ && _) = true ↔ max X.exposure (weighted (T.states v) X.peaks (fun _ => some 0)) ≤ some b
    rw [Bool.and_eq_true, optionMaxBound, optionBound, activeBound]
  | withinAfter a =>
    change (addExposure T X (commandExposure T a)).all (fun k => decide (k ≤ b)) = true ↔ _
    rw [optionBound, addExposureExact]
    rfl

private def pull (T : Table p) (A : Summary I v u) :
    AffineProbe (I.State u) I.Terminal → AffineProbe (I.State v) I.Terminal
  | .live test => .live (fun S => test (push A S))
  | .source z extra => .source z (fun S z => emit A.reasons S z ∨ extra (push A S) z)
  | .cap tail equiv => .cap (fun x => max (hazard T A x) (tail (advance T A x))) (by
      intro d x
      have shiftHazard := weightedShift (T.states v) x A.exposed d
      change max (weighted (T.states v) (shift d x) A.exposed) (tail (advance T A (shift d x))) = _
      rw [shiftHazard, advanceShift, equiv, feeMax]
      rfl)

private theorem pullExact (T : Table p) (A : Summary I v u)
    (q : AffineProbe (I.State u) I.Terminal) (s : AffineState (I.State v) I.Terminal) (b : Nat) :
    (pull T A q).holds b s ↔ q.holds b (applyAffine T A s) := by
  cases q with
  | live test =>
    change test (push A (support s.active)) ↔ test (support (advance T A s.active))
    rw [pushExact T A]
  | source z extra =>
    simp only [pull, ReplayAffineLowerBound.Probe.holds, applyAffine, pushExact T A, or_assoc]
  | cap tail equiv =>
    simp only [pull, ReplayAffineLowerBound.Probe.holds, applyAffine, optionMaxAssoc]

/-- One explicitly supplied, well-typed suffix and its current or final probe. -/
structure Tail (I : Interface.{i}) (v : I.View) where
  endpoint : I.View
  word : Word I v endpoint
  probe : Probe I endpoint

omit [Keys I] in
def Tail.query (tail : Tail I v) : Query I v :=
  tail.word.query tail.probe.query

def tailProbe (T : Table p) (tail : Tail I v) : AffineProbe (I.State v) I.Terminal :=
  pull T (tail.word.summarize T) (localProbe T tail.probe)

def tailEval (T : Table p) (tail : Tail I v) (X : Snapshot I v) (b : Nat) : Bool :=
  tail.probe.eval T ((tail.word.summarize T).apply T X) b

private theorem tailEvalExact (T : Table p) (tail : Tail I v) (X : Snapshot I v) (b : Nat) :
    tailEval T tail X b = true ↔ (tailProbe T tail).holds b (affineState X) := by
  refine (localExact T _ b tail.probe).trans ?_
  rw [applyAffineExact]
  exact (pullExact T (tail.word.summarize T) (localProbe T tail.probe) (affineState X) b).symm

theorem tail_exact (T : Table p) (tail : Tail I v) (b : Nat) {F : Residual I v}
    {s : AffineState (I.State v) I.Terminal} (h : Related b F s) :
    tail.query.Holds p b F ↔ (tailProbe T tail).holds b s := by
  obtain ⟨X, hX, rfl⟩ := h
  have next := Summary.apply_correct T (tail.word.summarize_correct T) hX
  exact (tail.word.query_holds b _ F).trans
    ((Probe.eval_correct T next _).symm.trans (tailEvalExact T tail X b))

/-- Interpret an independently covered family of typed phases using actual rows. -/
def interpretation (T : Table p) (C : Phases I v) (W : Word I v v)
    (tails : C.Index → Tail I v)
    (wrapWord : ∀ q, C.wrap q = W.query q)
    (suffixTail : ∀ j, C.suffix j = (tails j).query) (b : Nat) :
    Interpretation C (wordLap T W).toLap p b where
  related := Related b
  probe j := tailProbe T (tails j)
  suffix_exact h j := by
    rw [suffixTail]
    exact tail_exact T _ b h
  lap_exact h := by
    obtain ⟨G, hG, localLaw⟩ := wordLap_exact T W b h
    exact ⟨G, hG, fun q => by rw [wrapWord]; exact localLaw q⟩

/-- Test the exact active vector at the first two actual laps. -/
def checkRootShift (T : Table p) (W : Word I v v) (x : Vector (I.State v)) (rate : Nat) : Bool :=
  let A := W.summarize T
  let y := A.advance T x
  let z := A.advance T y
  (T.states v).all fun t => decide (z t = shift rate y t)

theorem checkRootShift_exact (T : Table p) (W : Word I v v) (X : Snapshot I v) (rate : Nat) :
    checkRootShift T W X.peaks rate = true ↔ RootShift (wordLap T W).toLap (affineState X) rate := by
  simp only [checkRootShift, List.all_eq_true, decide_eq_true_eq, RootShift, affineState]
  exact ⟨fun all => funext fun t => all t (T.allStates t), fun h t _ => congrFun h t⟩

private def tailBitsWithSummaries (T : Table p) (lap : Summary I v v) (suffix : Summary I v u)
    (q : Probe I u) (X : Snapshot I v) (b rate : Nat) : CheckedBits :=
  let first := lap.apply T X
  let test := fun s => q.eval T (suffix.apply T s) b
  bits (supportedLap T lap).toLap (affineState X) (pull T suffix (localProbe T q)) b rate
    first.peaks rfl (test X) (test first) (fun _ => test (lap.apply T first))

/-- Build the two direct exceptions and the cutoff from actual row observations. -/
def tailBits (T : Table p) (W : Word I v v) (tail : Tail I v) (X : Snapshot I v) (b rate : Nat) :
    CheckedBits :=
  tailBitsWithSummaries T (W.summarize T) (tail.word.summarize T) tail.probe X b rate

theorem tailBits_model (T : Table p) (W : Word I v v) (tail : Tail I v) (X : Snapshot I v)
    (b rate : Nat) (h : RootShift (wordLap T W).toLap (affineState X) rate) :
    (tailBits T W tail X b rate).Models
      (profile (wordLap T W).toLap (affineState X) (tailProbe T tail) b rate) := by
  unfold tailBits tailBitsWithSummaries
  apply bits_model _ _ _ _ _ h _ rfl
  · exact tailEvalExact T tail X b
  · change _ ↔ (tailProbe T tail).holds b ((supportedLap T (W.summarize T)).step (affineState X))
    rw [supportedLap_step]
    exact tailEvalExact T tail _ b
  · change _ ↔ (tailProbe T tail).holds b ((supportedLap T (W.summarize T)).step
      ((supportedLap T (W.summarize T)).step (affineState X)))
    rw [supportedLap_step, supportedLap_step]
    exact tailEvalExact T tail _ b

def checkTailThrough (T : Table p) (W : Word I v v) (tail : Tail I v)
    (X Y : Snapshot I v) (b l r U : Nat) : Bool :=
  let lap := W.summarize T
  let suffix := tail.word.summarize T
  let check := fun root rate => tailBitsWithSummaries T lap suffix tail.probe root b rate
  (check X l).compare (check Y r) U

theorem checkTailThrough_exact (T : Table p) (W : Word I v v) (tail : Tail I v)
    (X Y : Snapshot I v) (b l r U : Nat)
    (left : RootShift (wordLap T W).toLap (affineState X) l)
    (right : RootShift (wordLap T W).toLap (affineState Y) r) :
    checkTailThrough T W tail X Y b l r U = true ↔
      (profile (wordLap T W).toLap (affineState X) (tailProbe T tail) b l).checkThrough
      (profile (wordLap T W).toLap (affineState Y) (tailProbe T tail) b r) U :=
  compare_bits_exact _ _ _ _ _ (tailBits_model T W tail X b l left) (tailBits_model T W tail Y b r right)


omit [Keys I] in
private theorem maximaUnique {H : History I v} {x y : Vector (I.State v)}
    (hx : Maxima H x) (hy : Maxima H y) : x = y := by
  funext s
  cases a : x s with
  | none =>
    cases b : y s with
    | none => rfl
    | some k =>
      obtain ⟨_, reached, _⟩ := hx.2 s k (hy.1 s k b)
      simp [a] at reached
  | some k =>
    obtain ⟨j, b, le⟩ := hy.2 s k (hx.1 s k a)
    obtain ⟨k', hit, ge⟩ := hx.2 s j (hy.1 s j b)
    have equal : k = k' := Option.some.inj (a.symm.trans hit)
    subst k'
    rw [b, Nat.le_antisymm le ge]

private theorem advanceComp (T : Table p) {A B : Summary I v v} {E F : Effect I v v}
    (hA : A.Correct E) (hB : B.Correct F) (x : Vector (I.State v)) :
    advance T B (advance T A x) = advance T (A.comp T B) x := by
  let history : History I v := fun s k => x s = some k
  let root := FixedCapHistory.root history
  let snapshot : Snapshot I v := ⟨x, fun _ => false, none⟩
  have exactRoot : snapshot.Correct 0 root := by
    refine ⟨⟨fun _ _ h => h, fun _ k h => ⟨k, h, Nat.le_refl _⟩⟩, ?_, ?_⟩
    · intro z
      simp [snapshot, root, FixedCapHistory.root]
    · simp [snapshot, root, FixedCapHistory.root]
  have twice := (Summary.apply_correct T hB (Summary.apply_correct T hA exactRoot)).1
  have combined := (Summary.apply_correct T (Summary.comp_correct T hA hB) exactRoot).1
  rw [Effect.apply_comp] at combined
  exact maximaUnique twice combined

private theorem weightedShiftRight {S : Type j} (xs : List S) (x y : Vector S) (d : Nat) :
    weighted xs x (shift d y) = fee d (weighted xs x y) := by
  have same : weightedTotals xs x (shift d y) = (weightedTotals xs x y).map (· + d) := by
    simp only [weightedTotals, List.map_flatMap]
    apply congrArg (fun f => xs.flatMap f)
    funext s
    cases hx : x s <;> cases hy : y s <;> simp [shift, fee, hy, Nat.add_assoc]
  exact (congrArg List.max? same).trans (listShift _ _)

private def checkScaledRow {S : Type i} [DecidableEq S] [Hashable S]
    (base square : Std.HashMap S Nat) (rate : Nat) : Bool :=
  base.all (fun t k => square[t]? == some (k + rate)) &&
    square.all (fun t _ => base.contains t)

private theorem checkScaledRow_iff {S : Type i} [DecidableEq S] [Hashable S]
    (base square : Std.HashMap S Nat) (rate : Nat) :
    checkScaledRow base square rate = true ↔ ∀ t : S, square[t]? = fee rate base[t]? := by
  simp only [checkScaledRow, Bool.and_eq_true, Std.HashMap.all_eq_true_iff_forall_mem_getElem,
    beq_iff_eq, Std.HashMap.contains_iff_mem]
  constructor
  · rintro ⟨scaled, support⟩ t
    by_cases h : t ∈ base
    · rw [Std.HashMap.getElem?_eq_some_getElem h]
      exact scaled t h
    · have absent := Std.HashMap.getElem?_eq_none h
      rw [absent]
      exact Std.HashMap.getElem?_eq_none (fun member => h (support t member))
  · intro exactRow
    constructor
    · intro t member
      simpa [Std.HashMap.getElem?_eq_some_getElem member, fee] using exactRow t
    · intro t member
      by_contra absent
      have hit := exactRow t
      rw [Std.HashMap.getElem?_eq_some_getElem member, Std.HashMap.getElem?_eq_none absent] at hit
      cases hit

/-- Check the uncapped weighted identity by visiting the two attained supports. -/
def checkScaledReturn (T : Table p) (W : Word I v v) (rate : Nat) : Bool :=
  let A := W.summarize T
  let AA := A.comp T A
  (T.states v).all fun s => checkScaledRow (A.cell s).returns (AA.cell s).returns rate

theorem checkScaledReturn_rootShift (T : Table p) (W : Word I v v) (rate : Nat)
    (checked : checkScaledReturn T W rate = true) (s : AffineState (I.State v) I.Terminal) :
    RootShift (wordLap T W).toLap s rate := by
  let A := W.summarize T
  have hA := W.summarize_correct T
  change advance T A (advance T A s.active) = shift rate (advance T A s.active)
  rw [advanceComp T hA hA]
  funext t
  simp only [checkScaledReturn, List.all_eq_true, checkScaledRow_iff] at checked
  have entries : (fun m => (A.comp T A).returns m t) = shift rate (fun m => A.returns m t) :=
    funext fun m => checked m (T.allStates m) t
  simp only [advance, Summary.advance_eq, shift]
  change weighted (T.states v) s.active (fun m => (A.comp T A).returns m t) =
    fee rate (weighted (T.states v) s.active (fun m => A.returns m t))
  rw [entries, weightedShiftRight]

local instance replyEquality : {v : I.View} → (a : I.Command v) → DecidableEq (I.Response a) :=
  fun {_} a => Keys.response a


private theorem upperDisagrees (T : Table p) {left right : Vector (I.State v)} {H G : History I v}
    (hH : Maxima H left) (hG : Maxima G right) (b : Nat) (R : Replay I v u) (q : Probe I u)
    (upper : R.checkSeparation T left right b q = true) :
    ¬ ClientAgree p b (FixedCapHistory.root H) (FixedCapHistory.root G)
      ((R.expand.query q.query).spine.toClient false) := by
  intro agree
  have hit := (R.checkSeparation_correct T hH hG b q).1 upper
  exact hit.2 ((agree.observes p b _).1 hit.1)

/-- A depth-zero upper witness is minimal without a cycle or lower checks. -/
theorem minimum_zero (T : Table p) {left right : Vector (I.State v)} {H G : History I v}
    (hH : Maxima H left) (hG : Maxima G right) (b : Nat) (R : Replay I v u) (q : Probe I u)
    (depth : R.length + q.query.depth = 0)
    (upper : R.checkSeparation T left right b q = true) :
    let actual := R.expand.query q.query
    (¬ ClientAgree p b (FixedCapHistory.root H) (FixedCapHistory.root G) (actual.spine.toClient false)) ∧
      ∀ d (c : Client I d v), ¬ ClientAgree p b (FixedCapHistory.root H) (FixedCapHistory.root G) c →
        R.length + q.query.depth ≤ d :=
  ⟨upperDisagrees T hH hG b R q upper, fun d _ _ => depth.symm ▸ Nat.zero_le d⟩

/-- The checked actual upper witness is a minimum if all covered tails pass
their clipped comparison at the immediately smaller depth. -/
theorem minimum_client (T : Table p) (C : Phases I v) (cover : C.Covers) (W : Word I v v)
    (tails : C.Index → Tail I v) (wrapWord : ∀ q, C.wrap q = W.query q)
    (suffixTail : ∀ j, C.suffix j = (tails j).query)
    {left right : Vector (I.State v)} {H G : History I v}
    (hH : Maxima H left) (hG : Maxima G right) (b l r : Nat)
    (R : Replay I v u) (q : Probe I u)
    (upper : R.checkSeparation T left right b q = true)
    (shifts : 0 < R.length + q.query.depth →
      checkRootShift T W left l = true ∧ checkRootShift T W right r = true)
    (lower : 0 < R.length + q.query.depth → ∀ j,
      (C.suffix j).depth ≤ R.length + q.query.depth - 1 →
      checkTailThrough T W (tails j) (Snapshot.root T left) (Snapshot.root T right) b l r
        ((R.length + q.query.depth - 1 - (C.suffix j).depth) / C.length) = true) :
    let actual := R.expand.query q.query
    (¬ ClientAgree p b (FixedCapHistory.root H) (FixedCapHistory.root G) (actual.spine.toClient false)) ∧
      ∀ d (c : Client I d v), ¬ ClientAgree p b (FixedCapHistory.root H) (FixedCapHistory.root G) c →
        R.length + q.query.depth ≤ d := by
  dsimp only
  refine ⟨upperDisagrees T hH hG b R q upper, ?_⟩
  intro d c separate
  by_contra notLe
  have pos : 0 < R.length + q.query.depth := by omega
  obtain ⟨hL, hR⟩ := shifts pos
  let interpret := interpretation T C W tails wrapWord suffixTail b
  have leftShift := (checkRootShift_exact T W (Snapshot.root T left) l).1 hL
  have rightShift := (checkRootShift_exact T W (Snapshot.root T right) r).1 hR
  have checks : LowerChecks interpret (affineState (Snapshot.root T left))
      (affineState (Snapshot.root T right)) l r (R.length + q.query.depth - 1) :=
    fun j hj => (checkTailThrough_exact T W (tails j) _ _ b l r _
      leftShift rightShift).1 (lower pos j hj)
  apply separate
  apply FixedCapCover.client_of_bounded_queries
  intro test bound
  have small : test.depth ≤ R.length + q.query.depth - 1 := by omega
  have normalized := queries_through interpret cover (root_related T hH b) (root_related T hG b)
    leftShift rightShift checks test small
  exact (includeInitial_query b _ test).symm.trans (normalized.trans (includeInitial_query b _ test))

section ZeroControl

private abbrev terminalGraph : Interface where
  View := Unit
  State _ := Unit
  Command _ := Unit
  Response _ := Empty
  next := Empty.elim
  Terminal := Unit
  row _ _ o := o = .inr ()
  total _ _ := ⟨.inr (), rfl⟩

private def terminalPricing : Pricing terminalGraph where
  priced _ _ o k := o = .inr () ∧ k = 0
  project _ _ _ :=
    ⟨fun ending => ⟨0, ending, rfl⟩, fun ⟨_, ending, _⟩ => ending⟩

private def terminalTable : Table terminalPricing where
  views := [()]
  states _ := [()]
  commands _ := [()]
  responses _ := []
  allViews v := by cases v; simp
  allStates s := by cases s; simp
  allCommands a := by cases a; simp
  allResponses r := nomatch r
  rows _ _ := [(.inr (), 0)]
  exactRow _ _ _ _ := by simp [terminalPricing]

private instance : Keys terminalGraph where
  state _ := by change DecidableEq Unit; infer_instance
  stateHash _ := inferInstanceAs (Hashable Unit)
  response _ := by change DecidableEq Empty; infer_instance
  terminal := by change DecidableEq Unit; infer_instance
  terminalHash := by change Hashable Unit; infer_instance

private def emptyReplay : Replay terminalGraph () () := .word .nil

#guard emptyReplay.checkSeparation terminalTable (fun _ => some 0) (fun _ => none) 0 .live

example : ¬ ClientAgree (v := ()) terminalPricing 0
    (FixedCapHistory.root (fun _ k => some 0 = some k))
    (FixedCapHistory.root (fun _ k => none = some k)) (.halt (depth := 0) true) := by
  have fromPeaks (x : Unit → Option Nat) :
      Maxima (I := terminalGraph) (v := ()) (fun s k => x s = some k) x :=
    ⟨fun _ _ h => h, fun _ k h => ⟨k, h, Nat.le_refl k⟩⟩
  have live (x : Unit → Option Nat) :
      emptyReplay.check terminalTable x 0 .live = true ↔ ∃ s k, x s = some k :=
    emptyReplay.check_correct terminalTable (fromPeaks x) 0 .live
  have upper : emptyReplay.checkSeparation terminalTable (fun _ => some 0) (fun _ => none) 0 .live = true := by
    change (emptyReplay.check terminalTable (fun _ => some 0) 0 .live &&
      !emptyReplay.check terminalTable (fun _ => none) 0 .live) = true
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    refine ⟨(live _).2 ⟨(), 0, rfl⟩, fun passed => ?_⟩
    obtain ⟨_, _, impossible⟩ := (live _).1 passed
    cases impossible
  exact (minimum_zero terminalTable (fromPeaks (fun _ => some 0)) (fromPeaks (fun _ => none))
    0 emptyReplay .live rfl upper).1

end ZeroControl

section DenseShiftControl

private def denseRows (n : Nat) : List (((Σ _ : Unit, Fin n) ⊕ Empty) × Nat) :=
  (List.finRange n).map fun t => (.inl ⟨(), t⟩, 3)

private abbrev dense (n : Nat) : Interface where
  View := Unit
  State _ := Fin n
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row _ _ o := ∃ fee, (o, fee) ∈ denseRows n
  total s _ := ⟨.inl ⟨(), s⟩, 3, List.mem_map_of_mem (List.mem_finRange s)⟩

private def densePricing (n : Nat) : Pricing (dense n) where
  priced _ _ o fee := (o, fee) ∈ denseRows n
  project _ _ _ := Iff.rfl

private def denseTable (n : Nat) : Table (densePricing n) where
  views := [()]
  states _ := List.finRange n
  commands _ := [()]
  responses _ := [()]
  allViews v := by cases v; simp
  allStates s := List.mem_finRange s
  allCommands a := by cases a; simp
  allResponses r := by cases r; simp
  rows _ _ := denseRows n
  exactRow _ _ _ _ := Iff.rfl

private instance (n : Nat) : Keys (dense n) where
  state _ := inferInstanceAs (DecidableEq (Fin n))
  stateHash _ := inferInstanceAs (Hashable (Fin n))
  response _ := inferInstanceAs (DecidableEq Unit)
  terminal := inferInstanceAs (DecidableEq Empty)
  terminalHash := ⟨Empty.elim⟩

private def denseLap (n : Nat) : Word (dense n) () () := .edge () ()
private def densePeaks {n : Nat} (s : (dense n).State ()) : Option Nat := some s.val

#guard checkRootShift (denseTable 64) (denseLap 64) densePeaks 3
#guard checkRootShift (denseTable 256) (denseLap 256) densePeaks 3
#guard !checkRootShift (denseTable 64) (denseLap 64) densePeaks 4

private def baseRow : Std.HashMap Nat Nat := (∅ : Std.HashMap _ _).insert 0 0
private def squaredRow : Std.HashMap Nat Nat := (∅ : Std.HashMap _ _).insert 0 3

-- The fee and both sides of support are exact, including present zero.
#guard checkScaledRow baseRow squaredRow 3
#guard !checkScaledRow baseRow (squaredRow.insert 1 0) 3
#guard !checkScaledRow (baseRow.insert 1 0) squaredRow 3
#guard !checkScaledRow baseRow squaredRow 2

end DenseShiftControl

end Minerva.Transition.PricedLapInterpretation

/-- info: 'Minerva.Transition.PricedLapInterpretation.supportedLap_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.supportedLap_step

/-- info: 'Minerva.Transition.PricedLapInterpretation.root_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.root_related

/-- info: 'Minerva.Transition.PricedLapInterpretation.wordLap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.wordLap_exact

/-- info: 'Minerva.Transition.PricedLapInterpretation.tail_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.tail_exact

/-- info: 'Minerva.Transition.PricedLapInterpretation.checkRootShift_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.checkRootShift_exact

/-- info: 'Minerva.Transition.PricedLapInterpretation.tailBits_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.tailBits_model

/-- info: 'Minerva.Transition.PricedLapInterpretation.checkTailThrough_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.checkTailThrough_exact

/-- info: 'Minerva.Transition.PricedLapInterpretation.minimum_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.minimum_client


/-- info: 'Minerva.Transition.PricedLapInterpretation.checkScaledReturn_rootShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.checkScaledReturn_rootShift


/-- info: 'Minerva.Transition.PricedLapInterpretation.minimum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedLapInterpretation.minimum_zero

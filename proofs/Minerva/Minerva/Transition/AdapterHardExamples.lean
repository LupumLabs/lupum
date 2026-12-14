import Minerva.Transition.AdapterSource

set_option autoImplicit false

/-!
# Examples of the hard family

Definitions. Five source machines over `Bool`: `tiny` first halts at time 2, `bounce`
moves right and left and has no halting row, `stop` halts at once, `zigzag` (write 1, move
right, write 1, move left) first halts at time 4, and `erase` halts on a blank and writes
the blank over a 1, so its halt depends on the scanned symbol. The adapters are `five` (the
five-state local controller) and `three` for `tiny`, `wrong` (as `three`, with the
wrong scanned symbol in the halting header), `parity` for `bounce`, `stopOne` for `stop`,
and `six` for `zigzag`. `rightMoveWord`, `haltWord`, and `wrongWord` are words of DATA
letters and publications. The namespace `Evidence` holds the evaluation functions: the
reachable sizes of H and C, the minimal automaton of the open language of H, a determinized
exactness check, a lawfulness check, and the refutation of each adapter with one or two
memories.

Proofs by `decide`, checked by the kernel. `tiny_firstHalt`, `stop_firstHalt`, and
`zigzag_firstHalt` give the first halts at times 2, 0, and 4, and `bounce_running` shows no
halt in the first 50 steps. `tiny_streams` gives the three configuration streams of `tiny`.
`erase_firstHalt` gives the first halts of `erase` at times 4 and 0 on two inputs.
`tiny_clock` gives the clock of `tiny` at the bounds 1 and 2, and `list_agrees` shows that
the list simulator of `Minerva.Transition.AdapterClock` agrees with `haltedBy` on `tiny`,
`bounce`, `stop`, and `erase` for the bounds below 12; `erase` adds a halt on one scanned
symbol only and a blank write. `mutant_clock` shows that a clock one step ahead breaks the
specification of `haltedBy_iff`.
`response_five_three` and `response_parity` show that the responses are the configuration
streams for small times and positions, and `memAt_three_distinct` shows that the trigger
memories of `three` at times 0, 1, and 2 are distinct. `rightMove_check` shows that the
right-move check passes the genuine header and fails a wrong scanned symbol.
`haltWord_admitted`, `haltWord_open_canonical`, and `haltWord_open_product` show that H and
each lane of C x `three` admit the halting witness word. `wrongWord_refuted` shows that H
admits `wrongWord` and that no lane of C x `wrong` admits it.

Proofs through `Minerva.Transition.AdapterForcing` and `Minerva.Transition.AdapterWitness`.
`wrong_not_covers` and `wrong_not_good`: forced response at time 2 refutes `wrong`.
`tiny_lower`: every good adapter for `tiny` has at least 3 memories, for every initial
memory. `three_good`, `five_good`, and `stopOne_good` prove by a finite check
(`response_of_check`) that these adapters are good, so `three` attains the lower bound
`t + 1` for `tiny`. `tiny_run` and `zigzag_run` give the configurations as tapes, and
`tiny_tapeBound`, `stop_tapeBound`, and `zigzag_tapeBound` bound them. `trace_tiny_good`:
the trace adapter of `tiny` is good with 9 memories, and it is not a renaming of `three`.
`zigzag_not_good`: no adapter with 5 memories is good for `zigzag`, so the lower bound
`t + 1` is not attained in general. `zigzag_bounds`: for `zigzag`, no good adapter has 5 or
fewer memories, and one has 15. `six_good`: `six` is good for `zigzag`. `Ctl3.finite`:
`Ctl3` is finite. `tiny_hardShape` and `stop_hardShape`: the instances of `tiny` and `stop`
are in the fragment.

Proofs through `Minerva.Transition.AdapterLeast`. `least_tiny`, `least_stop`,
`least_zigzag`, `least_erase`, and `least_erase_nil` give the least memories 3, 1, 6, 5,
and 1: of `tiny`, `stop`, and `zigzag` on the empty input, and of `erase` on
`[true, true, false, true]` and on the empty input. Each is a `decide` proof through
`least_eq_compute`, with no tape lemma. On `[true, true, false, true]`, `erase` has
`K* = 3`, and its least memory is the lower bound `t + 1 = 5`. `zigzag_least`: for
`zigzag`, a good adapter with at most `m` memories exists exactly when `6 ≤ m`, a corollary
of `leastMemory`. `zigzag_bounds` and `six_good` give the two bounds directly.

Stated, proof owed. The module states no new proposition. `hardOf_goodRelabel` proves that
the restriction to initial memory 0 in `twoMemory` loses no generality.

Evaluations (`#guard`: evidence, not theorems). They read the languages of H and of C x T
through `hNext` and `laneStep`, and `laneComplete` proves this reading exact. H has 116
reachable states for `tiny`, 100 for `bounce`, and 64 for `stop`. C has 2988, 1853, and
1244, with every Choose target. The minimal automata of the open language of H have 58,
44, and 36 states. The determinized check of H against the three lanes of C x T finds no
mismatch for `three` (441 pairs, 619 product states), `five`, `parity`, and `stopOne`, and
it finds `wrongWord` for `wrong`. For `three`, `five`, and `stopOne`, the positive direction
is a theorem (`three_good`, `five_good`, `stopOne_good`); for `parity` it stays evidence,
because `response_of_check` needs a halt. The lawfulness check passes for `three` and
`wrong`, and `hardOf_lawful` proves lawfulness for every adapter. For `tiny`, a word that H
admits and no lane admits refutes each of the 100 one-memory adapters and each of the
160000 two-memory adapters with initial memory 0; `tiny_lower` proves this lower bound as
a theorem. For `bounce`, such a word refutes each of the 64 one-memory adapters; this stays
evidence. With `open_canonical_iff`, `open_product_iff`, and `Instance.good_iff`, a
refutation shows that the adapter is not good.
-/

namespace Minerva.Transition.Adapter.Hard.Examples

open Turing

/-- The three controls of the small halting machine. `q0` is the start (the default). -/
inductive Ctl3 where
  | q0
  | q1
  | qh
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- `q0` writes 1 and enters `q1`; `q1` moves right and enters `qh`; `qh` halts. -/
def tiny : TM0.Machine Bool Ctl3 := fun q _ =>
  match q with
  | .q0 => some (.q1, .write true)
  | .q1 => some (.qh, .move .right)
  | .qh => none

/-- The first halt of `tiny` on the empty input is at time 2. -/
theorem tiny_firstHalt : FirstHalt tiny [] 2 := by decide

/-- The three configurations of `tiny`, as streams. -/
theorem tiny_streams :
    enc (run tiny [] 0) 0 = .header .q0 false ∧ enc (run tiny [] 0) 1 = .pair false false ∧
    enc (run tiny [] 1) 0 = .header .q1 true ∧ enc (run tiny [] 1) 1 = .pair false false ∧
    enc (run tiny [] 2) 0 = .header .qh false ∧ enc (run tiny [] 2) 1 = .pair true false ∧
    enc (run tiny [] 2) 2 = .pair false false := by decide

/-- The five-state local controller. Memories 0, 1, and 2 wait (2 saturates), 3
is the extra row state, and 4 is the blank tail. -/
def five : Adapter Ctl3 (Fin 5) where
  init _ := 0
  observe m _ := m
  choose m _ z :=
    match m.val, z with
    | 0, false => (.pair false false, 1)
    | 1, false => (.pair false false, 2)
    | 2, false => (.pair false false, 2)
    | 0, true => (.header .q0 false, 4)
    | 1, true => (.header .q1 true, 4)
    | 2, true => (.header .qh false, 3)
    | 3, _ => (.pair true false, 4)
    | _, _ => (.pair false false, 4)
  receipt m _ := m

/-- A three-state controller: memory 1 also holds the row state, and memory 2 also holds
the tail. Three is the lower bound `t + 1` at `t = 2`; `three_good` and `tiny_lower` prove
that `three` is good with the least number of memories. -/
def three : Adapter Ctl3 (Fin 3) where
  init _ := 0
  observe m _ := m
  choose m _ z :=
    match m.val, z with
    | 0, false => (.pair false false, 1)
    | 1, false => (.pair true false, 2)
    | 0, true => (.header .q0 false, 2)
    | 1, true => (.header .q1 true, 2)
    | _, true => (.header .qh false, 1)
    | _, false => (.pair false false, 2)
  receipt m _ := m

/-- Both controllers answer a trigger at time `n` with the stream of `run tiny [] n`, for
`n < 5` and the first five symbols. -/
theorem response_five_three : ∀ n < 5, ∀ k < 5, response five n k = enc (run tiny [] n) k ∧
    response three n k = enc (run tiny [] n) k := by decide

/-- The trigger memories of `three` at times 0, 1, and 2 are distinct. -/
theorem memAt_three_distinct : memAt three 0 ≠ memAt three 1 ∧ memAt three 1 ≠ memAt three 2 ∧
    memAt three 0 ≠ memAt three 2 := by decide

/-- A word for the right-move check: a lane-one trigger at time 1 and a lane-two trigger
at time 2 with the guess `b₂`. -/
def rightMoveWord (b₂ : Out Ctl3) : List (Lt Ctl3) :=
  [.data false false (.pair false false) (.pair false false), .ok,
   .data true false (.header .q1 true) (.pair false false), .ok,
   .data false true (.pair false false) b₂]

/-- The genuine successor header passes the right-move check. A header with the wrong
scanned symbol fails it: H refuses `ok` and admits `pass`. -/
theorem rightMove_check : hRun tiny [] (rightMoveWord (.header .qh false) ++ [.ok]) ≠ none ∧
    hRun tiny [] (rightMoveWord (.header .qh true) ++ [.ok]) = none ∧
    hRun tiny [] (rightMoveWord (.header .qh true) ++ [.pass]) ≠ none := by decide

/-- The halting witness word: lane one triggers at the halting time 2, lane two one round
later, both with the guesses of the genuine streams, then three more rounds. -/
def haltWord : List (Lt Ctl3) :=
  [.data false false (.pair false false) (.pair false false), .ok,
   .data false false (.pair true false) (.pair true false), .ok,
   .data true false (.header .qh false) (.pair false false), .ok,
   .data false true (.pair true false) (.header .qh false), .ok,
   .data false false (.pair false false) (.pair true false), .ok,
   .data false false (.pair false false) (.pair false false), .ok]

/-- H admits the halting witness word, and so does each lane of C x `three`. -/
theorem haltWord_admitted : (hRun tiny [] haltWord).isSome = true ∧
    (laneRun tiny [] three .one haltWord).isSome = true ∧
    (laneRun tiny [] three .two haltWord).isSome = true ∧
    (laneRun tiny [] three .dummy haltWord).isSome = true := by decide

/-- H admits the halting witness word, through `open_of_hRun`. -/
theorem haltWord_open_canonical :
    ((canonical tiny []).system isInput).Open anchor.canonical haltWord :=
  open_of_hRun (by decide)

/-- C x `three` admits the halting witness word, through `open_of_laneRun`. -/
theorem haltWord_open_product :
    (product isInput (plant tiny []) three).Open (anchor.start three) haltWord :=
  open_of_laneRun (j := .one) (by decide)

/-- A wrong controller: the halting header carries the wrong scanned symbol. -/
def wrong : Adapter Ctl3 (Fin 3) where
  init _ := 0
  observe m _ := m
  choose m _ z :=
    match m.val, z with
    | 0, false => (.pair false false, 1)
    | 1, false => (.pair true false, 2)
    | 0, true => (.header .q0 false, 2)
    | 1, true => (.header .q1 true, 2)
    | _, true => (.header .qh true, 1)
    | _, false => (.pair false false, 2)
  receipt m _ := m

/-- The public distinguishing word for `wrong`: the guesses are its own outputs, the
monitor finds a violation, and H can publish `pass`. -/
def wrongWord : List (Lt Ctl3) :=
  [.data false false (.pair false false) (.pair false false), .ok,
   .data true false (.header .q1 true) (.pair true false), .ok,
   .data false true (.pair false false) (.header .qh true), .pass]

/-- H admits `wrongWord`, and no lane of C x `wrong` admits it. -/
theorem wrongWord_refuted : (hRun tiny [] wrongWord).isSome = true ∧
    laneRun tiny [] wrong .one wrongWord = none ∧
    laneRun tiny [] wrong .two wrongWord = none ∧
    laneRun tiny [] wrong .dummy wrongWord = none := by
  decide

/-- The two controls of the periodic machine. -/
inductive Ctl2 where
  | p0
  | p1
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A periodic machine: `p0` moves right and enters `p1`; `p1` moves left and enters
`p0`. -/
def bounce : TM0.Machine Bool Ctl2 := fun q _ =>
  match q with
  | .p0 => some (.p1, .move .right)
  | .p1 => some (.p0, .move .left)

/-- `bounce` does not halt in the first 50 steps. -/
theorem bounce_running : ∀ s < 50, (TM0.step bounce (run bounce [] s)).isSome = true := by
  decide

/-- A two-state parity controller for `bounce`, which never halts. -/
def parity : Adapter Ctl2 (Fin 2) where
  init _ := 0
  observe m _ := m
  choose m _ z :=
    match m.val, z with
    | 0, true => (.header .p0 false, 0)
    | _, true => (.header .p1 false, 0)
    | 0, false => (.pair false false, 1)
    | _, false => (.pair false false, 0)
  receipt m _ := m

/-- `parity` answers a trigger at time `n` with the stream of `run bounce [] n`, for
`n < 8` and the first five symbols. -/
theorem response_parity : ∀ n < 8, ∀ k < 5, response parity n k = enc (run bounce [] n) k := by
  decide

/-- The machine that halts at once. -/
def stop : TM0.Machine Bool Unit := fun _ _ => none

/-- A one-memory adapter for `stop`. -/
def stopOne : Adapter Unit (Fin 1) where
  init _ := 0
  observe m _ := m
  choose _ _ z := if z then (.header () false, 0) else (.pair false false, 0)
  receipt m _ := m

/-- The first halt of `stop` on the empty input is at time 0. -/
theorem stop_firstHalt : FirstHalt stop [] 0 := by decide

/-- `wrong` does not cover H: a covering adapter answers the trigger at time 2 with the
stream of `tiny`, and the halting header of `wrong` has the wrong scanned symbol. -/
theorem wrong_not_covers : ¬ Covers tiny [] wrong := by
  intro hC
  have h := congrFun (forced_of_covers hC 2) 0
  revert h
  decide

/-- `wrong` is not good. -/
theorem wrong_not_good : ¬ (hardOf tiny []).Good wrong :=
  fun hT => wrong_not_covers (covers_of_good hT)

/-- Every good adapter for `tiny` has at least three memories, for every initial memory.
It proves the lower bound that `lowerOne` and `lowerTwo` show by evaluation. -/
theorem tiny_lower {m : ℕ} (T : Adapter Ctl3 (Fin m)) (hT : (hardOf tiny []).Good T) : 3 ≤ m :=
  firstHaltMemoryLowerBound Ctl3 tiny [] 2 m T tiny_firstHalt hT

/-- The three configurations of `tiny`, as tapes. -/
theorem tiny_run : run tiny [] 0 = ⟨.q0, ⟨false, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run tiny [] 1 = ⟨.q1, ⟨true, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run tiny [] 2 = ⟨.qh, ⟨false, ListBlank.mk [true], ListBlank.mk []⟩⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- The tapes of `tiny` up to time 2 are blank beyond distance 1. -/
theorem tiny_tapeBound : TapeBound tiny [] 2 1 := by
  intro n hn k hk
  obtain ⟨h0, h1, h2⟩ := tiny_run
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases n with _ | _ | _ | n
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · omega

/-- `three` is good, as a theorem: a finite check by `decide` through `response_of_check`
and `good_iff_response`. It replaces the evaluation `check` for the positive direction. With
`tiny_lower`, `three` attains the lower bound `t + 1 = 3`. -/
theorem three_good : (hardOf tiny []).Good three :=
  good_iff_response.mpr (response_of_check tiny_firstHalt.1 tiny_tapeBound (by decide) 2
    (by decide) (by decide) (by decide))

/-- `five` is good. -/
theorem five_good : (hardOf tiny []).Good five :=
  good_iff_response.mpr (response_of_check tiny_firstHalt.1 tiny_tapeBound (by decide) 4
    (by decide) (by decide) (by decide))

/-- The tape of `stop` is blank. -/
theorem stop_tapeBound : TapeBound stop [] 0 0 := by
  intro n hn k _
  obtain rfl : n = 0 := by omega
  rfl

/-- `stopOne` is good. -/
theorem stopOne_good : (hardOf stop []).Good stopOne :=
  good_iff_response.mpr (response_of_check stop_firstHalt.1 stop_tapeBound (by decide) 0
    (by decide) (by decide) (by decide))

/-- The trace adapter of `tiny` is good, with 9 memories. It is not a renaming of `three`
(3 memories); the two have the same responses, and `good_iff_response` reads only those. -/
theorem trace_tiny_good : (hardOf tiny []).Good (trace tiny [] 2 1) ∧
    Fintype.card (TraceMem 2 1) = 9 ∧ IsEmpty (TraceMem 2 1 ≃ Fin 3) :=
  ⟨good_trace tiny_firstHalt.1 tiny_tapeBound, rfl,
    ⟨fun e => absurd (Fintype.card_congr e) (by simp)⟩⟩

/-- The five controls of the zigzag machine. -/
inductive Ctl5 where
  | z0
  | z1
  | z2
  | z3
  | z4
  deriving DecidableEq, Repr, Inhabited

/-- Write 1, move right, write 1, move left, halt. At distance 1 from the head, the only mark
is on the left at time 2 and on the right at time 4. -/
def zigzag : TM0.Machine Bool Ctl5 := fun q _ =>
  match q with
  | .z0 => some (.z1, .write true)
  | .z1 => some (.z2, .move .right)
  | .z2 => some (.z3, .write true)
  | .z3 => some (.z4, .move .left)
  | .z4 => none

/-- The first halt of `zigzag` on the empty input is at time 4. -/
theorem zigzag_firstHalt : FirstHalt zigzag [] 4 := by decide

/-- The five configurations of `zigzag`, as tapes. -/
theorem zigzag_run : run zigzag [] 0 = ⟨.z0, ⟨false, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run zigzag [] 1 = ⟨.z1, ⟨true, ListBlank.mk [], ListBlank.mk []⟩⟩ ∧
    run zigzag [] 2 = ⟨.z2, ⟨false, ListBlank.mk [true], ListBlank.mk []⟩⟩ ∧
    run zigzag [] 3 = ⟨.z3, ⟨true, ListBlank.mk [true], ListBlank.mk []⟩⟩ ∧
    run zigzag [] 4 = ⟨.z4, ⟨true, ListBlank.mk [], ListBlank.mk [true]⟩⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The tapes of `zigzag` up to time 4 are blank beyond distance 1. -/
theorem zigzag_tapeBound : TapeBound zigzag [] 4 1 := by
  intro n hn k hk
  obtain ⟨h0, h1, h2, h3, h4⟩ := zigzag_run
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rcases n with _ | _ | _ | _ | _ | n
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
  · omega

/-- The lower bound `t + 1` is not attained in general: `zigzag` first halts at 4, and no
adapter with 5 memories is good for it. With `t + 1` memories, every memory is a waiting
memory, so the tail of each response after its header is a suffix of one stream of waiting
outputs. The streams of times 2 and 4 have different pairs at distance 0 and are blank
beyond it, so no one stream has both tails as suffixes. -/
theorem zigzag_not_good (T : Adapter Ctl5 (Fin 5)) : ¬ (hardOf zigzag []).Good T := by
  intro hT
  have hR := good_iff_response.mp hT
  have hinj : Function.Injective fun n : Fin 5 => memAt T n := by
    intro a b hab
    have hr : response T a = response T b := by
      simp only [response]
      exact congrArg (respondFrom T) hab
    rw [hR, hR] at hr
    exact Fin.ext (run_injOn zigzag_firstHalt (by omega) (by omega) (enc_injective hr))
  have hsurj := Finite.injective_iff_surjective.mp hinj
  have hW : ∀ n (s : Fin 5), memAt T s = (T.choose (memAt T n) () true).2 → ∀ k,
      enc (run zigzag [] n) (k + 1) = (T.choose (memAt T (s + k)) () false).1 := by
    intro n s hs k
    rw [← hR n]
    simp only [response, respondFrom]
    rw [← hs, memAt, ← Function.iterate_add_apply, ← memAt, Nat.add_comm]
  obtain ⟨s₂, hs₂⟩ := hsurj (T.choose (memAt T 2) () true).2
  obtain ⟨s₄, hs₄⟩ := hsurj (T.choose (memAt T 4) () true).2
  have h2 := hW 2 s₂ hs₂
  have h4 := hW 4 s₄ hs₄
  have b2 : ∀ k, enc (run zigzag [] 2) (k + 2) = .pair false false := fun k =>
    zigzag_tapeBound 2 (by omega) (k + 1) (by omega)
  have b4 : ∀ k, enc (run zigzag [] 4) (k + 2) = .pair false false := fun k =>
    zigzag_tapeBound 4 (by omega) (k + 1) (by omega)
  have e2 : enc (run zigzag [] 2) 1 = .pair true false := by decide
  have e4 : enc (run zigzag [] 4) 1 = .pair false true := by decide
  rcases lt_trichotomy (s₂ : ℕ) s₄ with h | h | h
  · have := h4 0
    rw [e4, Nat.add_zero, show (s₄ : ℕ) = s₂ + ((s₄ - s₂ - 1) + 1) by omega, ← h2, b2] at this
    exact absurd this (by decide)
  · have := h4 0
    rw [e4, Nat.add_zero, ← h, ← Nat.add_zero (s₂ : ℕ), ← h2, e2] at this
    exact absurd this (by decide)
  · have := h2 0
    rw [e2, Nat.add_zero, show (s₂ : ℕ) = s₄ + ((s₂ - s₄ - 1) + 1) by omega, ← h4, b4] at this
    exact absurd this (by decide)

/-- For `zigzag`, no good adapter has 5 or fewer memories, and the trace adapter gives a good
adapter with 15 = (4 + 1) * (1 + 2). The least count is 6 (`zigzag_least`). -/
theorem zigzag_bounds : ¬ (hardOf zigzag []).ExactWithin 5 ∧
    (hardOf zigzag []).ExactWithin 15 := by
  refine ⟨fun ⟨m, hm, T, hT⟩ => ?_, exactWithin_trace zigzag_firstHalt.1 zigzag_tapeBound⟩
  have hl := firstHaltMemoryLowerBound _ zigzag [] 4 m T zigzag_firstHalt hT
  obtain rfl : m = 5 := by omega
  exact zigzag_not_good T hT

/-- A six-memory adapter for `zigzag`. Memories 0 to 4 wait, and 4 holds. Memory 4 also
emits the blank tail, 3 the left mark, and 5 the right mark. -/
def six : Adapter Ctl5 (Fin 6) where
  init _ := 0
  observe m _ := m
  choose m _ z :=
    match m.val, z with
    | 0, false => (.pair false false, 1)
    | 1, false => (.pair false false, 2)
    | 2, false => (.pair false false, 3)
    | 3, false => (.pair true false, 4)
    | 0, true => (.header .z0 false, 4)
    | 1, true => (.header .z1 true, 4)
    | 2, true => (.header .z2 false, 3)
    | 3, true => (.header .z3 true, 3)
    | 4, true => (.header .z4 true, 5)
    | 5, _ => (.pair false true, 4)
    | _, _ => (.pair false false, 4)
  receipt m _ := m

/-- `six` is good for `zigzag`: a finite check by `decide` through `response_of_check` and
`good_iff_response`. -/
theorem six_good : (hardOf zigzag []).Good six :=
  good_iff_response.mpr (response_of_check zigzag_firstHalt.1 zigzag_tapeBound (by decide) 4
    (by decide) (by decide) (by decide))

/-- The least memory of `tiny` on the empty input is 3: `t = 2`, `K* = 1`, and `D` has 2
elements, so `least = 3 + 2 - 2`. A `decide` proof through `least_eq_compute`, with no tape
lemma. `three_good` attains the value, and `tiny_lower` proves it as a lower bound. -/
theorem least_tiny : Least.least tiny [] 2 = 3 := by
  rw [Least.least_eq_compute]
  decide

/-- The least memory of `stop` on the empty input is 1: `t = 0`, `K* = 0`, and `D` has 1
element, the blank stream. `stopOne_good` attains the value. -/
theorem least_stop : Least.least stop [] 0 = 1 := by
  rw [Least.least_eq_compute]
  decide

/-- The least memory of `zigzag` on the empty input is 6: `t = 4`, `K* = 1`, and `D` has 3
elements, so `least = 5 + 3 - 2`. `six_good` attains the value. -/
theorem least_zigzag : Least.least zigzag [] 4 = 6 := by
  rw [Least.least_eq_compute]
  decide

/-- The least memory count of a good adapter for `zigzag` is 6: a good adapter with at most
`m` memories exists exactly when `6 ≤ m`. A corollary of `leastMemory` and `least_zigzag`.
`zigzag_bounds` and `six_good` give the two bounds directly: no good adapter has 5
memories, and `six` is good. The count is above the lower bound `t + 1 = 5` and below the
trace bound 15. -/
theorem zigzag_least (m : ℕ) : (hardOf zigzag []).ExactWithin m ↔ 6 ≤ m := by
  rw [Least.leastMemory zigzag_firstHalt, least_zigzag]

/-- `tiny` has three controls. -/
instance Ctl3.finite : Finite Ctl3 :=
  Finite.of_injective (fun q : Ctl3 => match q with
    | .q0 => (0 : Fin 3)
    | .q1 => 1
    | .qh => 2)
    (by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- The hard instance of `tiny` is in the fragment. The evaluations count 116 reachable
states of H and 2988 of C. With `|Q| = 3` and `inp = []`, the finite sets of
`HSt.finite_within` and `CSt.finite_within` have 1372 and 117653 elements. -/
theorem tiny_hardShape : HardShape (hardOf tiny []) 1 := hardOf_hardShape tiny []

/-- The hard instance of `stop` is in the fragment; its control type is `Unit`. -/
theorem stop_hardShape : HardShape (hardOf stop []) 1 := hardOf_hardShape stop []

/-- The clock of `tiny` on the empty input: it has halted by time 2 and not by time 1. -/
theorem tiny_clock : haltedBy tiny [] 2 = true ∧ haltedBy tiny [] 1 = false := by decide

/-- A machine whose halt depends on the scanned symbol. At `p0` it halts on a blank and
writes the blank over a 1; `p1` moves right and enters `p0`. -/
def erase : TM0.Machine Bool Ctl2 := fun q a =>
  match q, a with
  | .p0, false => none
  | .p0, true => some (.p1, .write false)
  | .p1, _ => some (.p0, .move .right)

/-- `erase` first halts at time 4 on `[true, true, false, true]` and at time 0 on the empty
input: at `p0` it steps on a 1 and halts on a blank. -/
theorem erase_firstHalt :
    FirstHalt erase [true, true, false, true] 4 ∧ FirstHalt erase [] 0 := by
  decide

/-- The least memory of `erase` on `[true, true, false, true]` is 5: `t = 4`, `K* = 3`, and
`D` has 4 elements, so `least = 5 + 4 - 4 = t + 1`. The lower bound `t + 1` holds with
equality (`least_eq_succ_iff`), with a mark at distance 2. -/
theorem least_erase : Least.least erase [true, true, false, true] 4 = 5 := by
  rw [Least.least_eq_compute]
  decide

/-- The least memory of `erase` on the empty input is 1: it halts at once. -/
theorem least_erase_nil : Least.least erase [] 0 = 1 := by
  rw [Least.least_eq_compute]
  decide

/-- The list simulator of `Minerva.Transition.AdapterClock` agrees with `haltedBy` on
`tiny`, `bounce`, `stop`, and `erase`, for the bounds below 12. On `erase`, the halt depends
on the scanned symbol, and the list simulator holds the written blanks as list cells. -/
theorem list_agrees :
    (∀ k < 12, lhalted tiny ((lnext tiny)^[k] (linit [])) = haltedBy tiny [] k) ∧
    (∀ k < 12, lhalted tiny ((lnext tiny)^[k] (linit [true, false])) =
      haltedBy tiny [true, false] k) ∧
    (∀ k < 12, lhalted bounce ((lnext bounce)^[k] (linit [])) = haltedBy bounce [] k) ∧
    (∀ k < 12, lhalted stop ((lnext stop)^[k] (linit [])) = haltedBy stop [] k) ∧
    (∀ k < 12, lhalted erase ((lnext erase)^[k] (linit [true, true, false, true])) =
      haltedBy erase [true, true, false, true] k) := by
  decide

/-- A clock one step ahead breaks the specification of `haltedBy_iff`. At the bound 1 it
reads `haltedBy tiny [] 2 = true`, but `tiny` has no first halt at or before time 1. -/
theorem mutant_clock :
    ¬ ∀ k, haltedBy tiny [] (k + 1) = true ↔ ∃ t ≤ k, FirstHalt tiny [] t := by
  intro h
  exact absurd (haltedBy_iff.mpr ((h 1).mp (by decide))) (by decide)

end Minerva.Transition.Adapter.Hard.Examples

/-! # Evidence by evaluation

The functions below are evaluation tools. Their results are evidence, not theorems. They
read the languages of H and of C x T through `hRun`, `hNext`, and `laneStep`. This reading
rests on `laneComplete`, a theorem: the open languages are the domains of `hRun` and of the
lane runs. The search code itself is not proved. For `tiny`, two results are also theorems:
`three_good` proves the positive direction for `three`, and `tiny_lower` proves the lower
bound. -/

namespace Minerva.Transition.Adapter.Hard.Evidence

open Turing Std

variable {Q : Type} [DecidableEq Q] [Inhabited Q] [Hashable Q]

/-- The outputs over the listed controls: each header, then the four pairs. -/
def allOut (qs : List Q) : List (Out Q) :=
  qs.flatMap (fun q => [Out.header q false, Out.header q true]) ++
    [.pair false false, .pair false true, .pair true false, .pair true true]

/-- The letters over the listed controls: each DATA letter, then the three publications. -/
def allLetters (qs : List Q) : List (Lt Q) :=
  ([false, true].flatMap fun a₁ => [false, true].flatMap fun a₂ =>
    (allOut qs).flatMap fun b₁ => (allOut qs).map fun b₂ => Lt.data a₁ a₂ b₁ b₂) ++
    [.ok, .pass, .fail]

/-- The number of reachable states of H. -/
partial def hReach (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) : Nat := Id.run do
  let letters := allLetters qs
  let mut seen : HashSet (HSt Q) := HashSet.emptyWithCapacity 1024
  let mut todo : Array (HSt Q) := #[.await DSt.init]
  seen := seen.insert (.await DSt.init)
  while h : todo.size > 0 do
    let p := todo.back
    todo := todo.pop
    for a in letters do
      match hNext M inp p a with
      | some q => if !seen.contains q then seen := seen.insert q; todo := todo.push q
      | none => pure ()
  return seen.size

/-- The number of reachable states of C as a plant, with every Choose target. -/
partial def cReach (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) : Nat := Id.run do
  let letters := allLetters qs
  let outs := allOut qs
  let succ : CSt Q → List (CSt Q) := fun p =>
    let ls := letters.filterMap (cNext M inp p)
    let ss := match p with
      | .init => [.await .dummy DSt.init false, .await .one DSt.init false, .await .two DSt.init false]
      | .sel j d bad e _ b => outs.map (cTarget j d bad e b)
      | _ => []
    ls ++ ss
  let mut seen : HashSet (CSt Q) := HashSet.emptyWithCapacity 4096
  let mut todo : Array (CSt Q) := #[.init]
  seen := seen.insert .init
  while h : todo.size > 0 do
    let p := todo.back
    todo := todo.pop
    for q in succ p do
      if !seen.contains q then seen := seen.insert q; todo := todo.push q
  return seen.size

/-- The determinized check of the languages of Theorem V for one supplied adapter: H
against the three lanes of C x T, letter by letter. It returns the number of reached
pairs, the number of distinct product states, and the first mismatch, if any. At each
DATA letter, it also checks that each live lane enables the letter exactly when H does.
For `three`, `five`, and `stopOne`, `three_good`, `five_good`, and `stopOne_good` prove the
positive direction as theorems. -/
partial def check (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) {m : Nat}
    (T : Adapter Q (Fin m)) : Nat × Nat × Option (List (Lt Q)) := Id.run do
  let letters := allLetters qs
  let start : HSt Q × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) :=
    (.await DSt.init, some (.await .dummy DSt.init false, T.init ()),
      some (.await .one DSt.init false, T.init ()), some (.await .two DSt.init false, T.init ()))
  let mut seen : HashSet (HSt Q × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) ×
    Option (CSt Q × Fin m)) := HashSet.emptyWithCapacity 65536
  let mut states : HashSet (CSt Q × Fin m) := HashSet.emptyWithCapacity 65536
  let mut todo : Array (_ × List (Lt Q)) := #[(start, [])]
  seen := seen.insert start
  let mut bad : Option (List (Lt Q)) := none
  while h : todo.size > 0 do
    let ((hs, l0, l1, l2), w) := todo.back
    todo := todo.pop
    for p in [l0, l1, l2] do
      if let some s := p then states := states.insert s
    for a in letters do
      let h' := hNext M inp hs a
      let st := fun (p : Option (CSt Q × Fin m)) => p.bind fun s => laneStep M inp T s a
      let n0 := st l0
      let n1 := st l1
      let n2 := st l2
      let cAlive := n0.isSome || n1.isSome || n2.isSome
      if a.isData then
        for (p, n) in [(l0, n0), (l1, n1), (l2, n2)] do
          if p.isSome && n.isSome != h'.isSome && bad.isNone then bad := some (w ++ [a])
      match h' with
      | none => if cAlive && bad.isNone then bad := some (w ++ [a])
      | some hq =>
        if !cAlive then
          if bad.isNone then bad := some (w ++ [a])
        else
          let nxt := (hq, n0, n1, n2)
          if !seen.contains nxt then
            seen := seen.insert nxt
            todo := todo.push (nxt, w ++ [a])
  return (seen.size, states.size, bad)

/-- The number of states of the minimal deterministic automaton of the open language of H.
Every reachable state accepts, so the partition starts from one class and the dead
state. -/
partial def hMinimal (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) : Nat := Id.run do
  let letters := (allLetters qs).toArray
  let mut idx : HashMap (HSt Q) Nat := {}
  let mut arr : Array (HSt Q) := #[.await DSt.init]
  idx := idx.insert (.await DSt.init) 0
  let mut i := 0
  while i < arr.size do
    let p := arr[i]?.getD (.await DSt.init)
    for a in letters do
      if let some q := hNext M inp p a then
        if !idx.contains q then
          idx := idx.insert q arr.size
          arr := arr.push q
    i := i + 1
  let n := arr.size
  let tbl : Array (Array Nat) := arr.map fun p => letters.map fun a =>
    match hNext M inp p a with
    | some q => idx.getD q n
    | none => n
  let mut cls : Array Nat := Array.replicate (n + 1) 0
  cls := cls.set! n 1
  let mut count := 2
  let mut changed := true
  while changed do
    let mut sig : HashMap (Nat × List Nat) Nat := {}
    let mut ncls : Array Nat := Array.replicate (n + 1) 0
    let mut k := 0
    for s in [0:n+1] do
      let row := if s < n then (tbl[s]!).toList.map (fun t => cls[t]!) else []
      let key := (cls[s]!, row)
      match sig.get? key with
      | some c => ncls := ncls.set! s c
      | none => sig := sig.insert key k; ncls := ncls.set! s k; k := k + 1
    changed := k != count
    count := k
    cls := ncls
  return count - 1

/-- The shortest script on which the guesses equal the actual lane outputs of `T` and the
monitor finds a violation, as a public word that ends in `pass`. -/
partial def badWord (M : TM0.Machine Bool Q) (inp : List Bool) {m : Nat} (T : Adapter Q (Fin m)) :
    Option (List (Lt Q)) := Id.run do
  let start : DSt Q × Fin m × Fin m := (DSt.init, T.init (), T.init ())
  let mut seen : HashSet (DSt Q × Fin m × Fin m) := HashSet.emptyWithCapacity 1024
  seen := seen.insert start
  let mut frontier : Array ((DSt Q × Fin m × Fin m) × List (Lt Q)) := #[(start, [])]
  while frontier.size > 0 do
    let mut nxt : Array ((DSt Q × Fin m × Fin m) × List (Lt Q)) := #[]
    for ((d, m₁, m₂), w) in frontier do
      for a₁ in [false, true] do
        for a₂ in [false, true] do
          let r₁ := T.choose m₁ () a₁
          let r₂ := T.choose m₂ () a₂
          let s := dStep M inp d a₁ a₂ r₁.1 r₂.1
          let w' := w ++ [Lt.data a₁ a₂ r₁.1 r₂.1]
          if s.2 then return some (w' ++ [Lt.pass])
          let k := (s.1, r₁.2, r₂.2)
          if !seen.contains k then
            seen := seen.insert k
            nxt := nxt.push (k, w' ++ [Lt.ok])
    frontier := nxt
  return none

/-- Every transducer over `Fin 2` with initial memory 0. `hardOf_goodRelabel` proves that
the restriction to initial memory 0 loses no generality for the hard instance. -/
def twoMemory (qs : List Q) : List (Adapter Q (Fin 2)) :=
  let outs := allOut qs
  let entries : List (Out Q × Fin 2) := outs.flatMap fun y => [(y, 0), (y, 1)]
  entries.flatMap fun e00 => entries.flatMap fun e01 => entries.flatMap fun e10 =>
    entries.map fun e11 =>
      { init := fun _ => 0, observe := fun m _ => m, receipt := fun m _ => m,
        choose := fun m _ z => match m.val, z with
          | 0, false => e00
          | 0, true => e01
          | _, false => e10
          | _, true => e11 }

/-- A refutation: H admits the word, and no lane of C x T admits it. -/
def refutes (M : TM0.Machine Bool Q) (inp : List Bool) {m : Nat} (T : Adapter Q (Fin m))
    (w : List (Lt Q)) : Bool :=
  (hRun M inp w).isSome && (laneRun M inp T .one w).isNone && (laneRun M inp T .two w).isNone &&
    (laneRun M inp T .dummy w).isNone

/-- The number of two-memory transducers, and the number that a word of `badWord`
refutes. For `tiny`, `tiny_lower` proves the lower bound as a theorem, for every initial
memory. -/
def lowerTwo (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) : Nat × Nat :=
  let ts := twoMemory (Q := Q) qs
  (ts.length, ts.foldl (fun n T => match badWord M inp T with
    | some w => if refutes M inp T w then n + 1 else n
    | none => n) 0)

/-- Every transducer over `Fin 1`. -/
def oneMemory (qs : List Q) : List (Adapter Q (Fin 1)) :=
  let outs := allOut qs
  outs.flatMap fun y₀ => outs.map fun y₁ =>
    { init := fun _ => 0, observe := fun m _ => m, receipt := fun m _ => m,
      choose := fun _ _ z => if z then (y₁, 0) else (y₀, 0) }

/-- The number of one-memory transducers, and the number that a word of `badWord`
refutes. For `tiny`, `tiny_lower` proves the lower bound as a theorem. -/
def lowerOne (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) : Nat × Nat :=
  let ts := oneMemory (Q := Q) qs
  (ts.length, ts.foldl (fun n T => match badWord M inp T with
    | some w => if refutes M inp T w then n + 1 else n
    | none => n) 0)

/-- No new behavior and receptiveness, for one supplied adapter: along every word that H
admits, no lane of C x T admits a letter that H refuses, and each live lane enables an
input exactly when H does. A lane can stop where H continues; that is a language
mismatch, not a receptiveness failure. It returns `true` when it finds no violation.
`hardOf_lawful` proves lawfulness for every adapter. -/
partial def lawfulCheck (M : TM0.Machine Bool Q) (inp : List Bool) (qs : List Q) {m : Nat}
    (T : Adapter Q (Fin m)) : Bool := Id.run do
  let letters := allLetters qs
  let start : HSt Q × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) :=
    (.await DSt.init, some (.await .dummy DSt.init false, T.init ()),
      some (.await .one DSt.init false, T.init ()), some (.await .two DSt.init false, T.init ()))
  let mut seen : HashSet (HSt Q × Option (CSt Q × Fin m) × Option (CSt Q × Fin m) ×
    Option (CSt Q × Fin m)) := HashSet.emptyWithCapacity 65536
  let mut todo := #[start]
  seen := seen.insert start
  while h : todo.size > 0 do
    let (hs, l0, l1, l2) := todo.back
    todo := todo.pop
    for a in letters do
      let h' := hNext M inp hs a
      let st := fun (p : Option (CSt Q × Fin m)) => p.bind fun s => laneStep M inp T s a
      let ns := [st l0, st l1, st l2]
      for (p, n) in [(l0, ns[0]!), (l1, ns[1]!), (l2, ns[2]!)] do
        if p.isSome && n.isSome && h'.isNone then return false
        if a.isData && p.isSome && n.isSome != h'.isSome then return false
      if let some hq := h' then
        let nxt := (hq, ns[0]!, ns[1]!, ns[2]!)
        if !seen.contains nxt then
          seen := seen.insert nxt
          todo := todo.push nxt
  return true

end Minerva.Transition.Adapter.Hard.Evidence

/-! ## Evaluations (`#guard`: evidence, not theorems; their language reading rests on
`laneComplete`) -/

section Evaluations

open Minerva.Transition.Adapter.Hard Minerva.Transition.Adapter.Hard.Examples
  Minerva.Transition.Adapter.Hard.Evidence

/-! Reachable sizes: H, and C with every Choose target, for the three machines. -/
#guard hReach tiny [] [Ctl3.q0, .q1, .qh] = 116 && cReach tiny [] [Ctl3.q0, .q1, .qh] = 2988
#guard hReach bounce [] [Ctl2.p0, .p1] = 100 && cReach bounce [] [Ctl2.p0, .p1] = 1853
#guard hReach stop [] [()] = 64 && cReach stop [] [()] = 1244
/-! The minimal automata of the open language of H. -/
#guard hMinimal tiny [] [Ctl3.q0, .q1, .qh] = 58 && hMinimal bounce [] [Ctl2.p0, .p1] = 44 &&
  hMinimal stop [] [()] = 36
/-! Exactness by evaluation: reached pairs, reached product states, and no mismatch.
`three_good`, `five_good`, and `stopOne_good` prove the positive direction as theorems. -/
#guard check tiny [] [Ctl3.q0, .q1, .qh] three = (441, 619, none)
#guard (check tiny [] [Ctl3.q0, .q1, .qh] five).2.2.isNone
#guard (check tiny [] [Ctl3.q0, .q1, .qh] wrong).2.2 = some wrongWord
#guard (check bounce [] [Ctl2.p0, .p1] parity).2.2.isNone
#guard (check stop [] [()] stopOne).2.2.isNone
/-! No new behavior and receptiveness hold for an exact and for a non-exact adapter.
`hardOf_lawful` proves both for every adapter. -/
#guard lawfulCheck tiny [] [Ctl3.q0, .q1, .qh] three && lawfulCheck tiny [] [Ctl3.q0, .q1, .qh] wrong
/-! Refutations. For `tiny`, a word refutes each of the 160000 two-memory transducers with
initial memory 0 and each of the 100 one-memory transducers. For `bounce`, a word refutes
each of the 64 one-memory transducers. `tiny_lower` proves the lower bound for `tiny` as a
theorem. -/
#guard lowerTwo tiny [] [Ctl3.q0, .q1, .qh] = (160000, 160000)
#guard lowerOne tiny [] [Ctl3.q0, .q1, .qh] = (100, 100)
#guard lowerOne bounce [] [Ctl2.p0, .p1] = (64, 64)

end Evaluations

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.Ctl3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.Ctl3

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_firstHalt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_streams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_streams

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.five' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.five

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.three

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.response_five_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.response_five_three

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.memAt_three_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.memAt_three_distinct

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.rightMoveWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.rightMoveWord

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.rightMove_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.rightMove_check

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.haltWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.haltWord

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.haltWord_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.haltWord_admitted

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.haltWord_open_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.haltWord_open_canonical

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.haltWord_open_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.haltWord_open_product

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.wrong' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.wrong

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.wrongWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.wrongWord

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.wrongWord_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.wrongWord_refuted

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.Ctl2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.Ctl2

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.bounce' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.bounce

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.bounce_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.bounce_running

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.parity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.parity

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.response_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.response_parity

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stop

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stopOne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stopOne

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stop_firstHalt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stop_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.wrong_not_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.wrong_not_covers

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.wrong_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.wrong_not_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_lower

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_run

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_tapeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.three_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.three_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.five_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.five_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stop_tapeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stop_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stopOne_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stopOne_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.trace_tiny_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.trace_tiny_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.Ctl5' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.Ctl5

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_firstHalt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_run

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_tapeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_not_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_bounds

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.six' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.six

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.six_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.six_good

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.least_tiny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.least_tiny

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.least_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.least_stop

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.least_zigzag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.least_zigzag

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.zigzag_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.zigzag_least

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.Ctl3.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.Ctl3.finite

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_hardShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_hardShape

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.stop_hardShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.stop_hardShape

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.tiny_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.tiny_clock

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.erase

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.erase_firstHalt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.erase_firstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.least_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.least_erase

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.least_erase_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.least_erase_nil

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.list_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.list_agrees

/-- info: 'Minerva.Transition.Adapter.Hard.Examples.mutant_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Examples.mutant_clock

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.allOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.allOut

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.allLetters' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.allLetters

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.hReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.hReach

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.cReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.cReach

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.check

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.hMinimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.hMinimal

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.badWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.badWord

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.twoMemory' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.twoMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.refutes

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.lowerTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.lowerTwo

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.oneMemory' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.oneMemory

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.lowerOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.lowerOne

/-- info: 'Minerva.Transition.Adapter.Hard.Evidence.lawfulCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Evidence.lawfulCheck

import Minerva.Transition.AdapterCutoff
import Mathlib.Computability.TuringMachine.PostTuringMachine

set_option autoImplicit false

/-!
# The hard family of the no-cutoff theorem

 over the generic adapter model, with a Mathlib TM0 machine over `Bool` as the source.

Definitions. `enc` writes a configuration as a stream: the header (control and scanned
symbol), then the left and right tape symbols by distance. `run` iterates the total
successor `next`, which stutters at a halt, and `FirstHalt M inp t` holds when the source
first halts at time `t`. The forcing monitor D runs three checks in parallel: the initial
configuration, equal triggers on both lanes, and the successor across adjacent triggers.
H (`canonical`) publishes `ok` while D finds no violation, and after a violation it
admits `pass` and `fail`. C (`plant`) chooses a lane (dummy, one, or two) by a silent row.
In each round it gives the local observation of that lane to T as the private value of
one Choose row, and it records a discrepancy between the encoding of T and the guess of
the lane. A lane with a discrepancy publishes `pass` at a violation; other lanes publish
`fail`. `hardOf M inp` is the instance with one anchor, and `hard U inputOf` is the family
over `Nat.Partrec.Code`. The control type `Q` fixes every carrier, and the memories of an
adapter are `Fin m` with `m` unbounded. `response T n` is the output stream of T after a
trigger at time `n`, with waiting observations after it. `laneRun` runs one lane of
C x T on a word, and `hRun` runs H. `settle` applies the Choose row of a Choose state.
`memOf`, `monitorOf`, and `flagOf` give the memory of T, the run of D, and the
discrepancy flag of a lane as folds over a word.

Proofs. `response_factorization` holds by definition: the response reads only the memory
at the trigger. `enc_injective`: the stream determines the configuration. `run_injOn`:
the configurations at times `0` to `t` are pairwise distinct when the first halt is at
`t`. `haltedBy_iff`: the bounded clock finds a first halt at or before the bound.
`open_of_laneRun` and `open_of_hRun` are the soundness of the two run functions: a lane
run is a run of C x T, and an `hRun` run is a run of H. `laneComplete` proves the converse,
`LaneComplete`: `hRun_of_reach` and `laneRun_of_reach` invert `Reach`, and
`open_canonical_iff` and `open_product_iff` give the two open languages as the domains of
the run functions. `laneRun_live` is the lane invariant before the verdict: the memory,
the state of D, and the discrepancy flag of a lane run are `memOf`, `monitorOf`, and
`flagOf`. `laneRun_tail` gives the run at and after the verdict: the verdict follows a
violation, and the memory stays. `lower_of_forced` is the cardinality step: a forced
response gives `t + 1 ≤ m`, by pigeonhole on the trigger memories. `repairA` and
`noComputableCutoff_of_owed` give the Repair A premises for the hard family. `theoremN_of`
and `firstHaltMemoryLowerBound_of` derive `TheoremN` and `FirstHaltMemoryLowerBound` from
`HaltingWitnessAll` and `ForcedResponseAll`.

Stated here, proved in later leaves. `Minerva.Transition.AdapterForcing` proves
`ForcedResponse`, `ForcedResponseAll`, and `FirstHaltMemoryLowerBound` (with `δ = 0`).
`Minerva.Transition.AdapterWitness` proves `HaltingWitness`, `HaltingWitnessAll`,
`TheoremN`, and `HardInstanceShape` (under `Finite Q`). `Minerva.Transition.AdapterSource`
proves `SourceExists`.

Stated, proof owed. Nothing. `Universal` and `ClockComputable` are the source premises of
`TheoremN`, and the content of `TheoremN` rests on `SourceExists`.

Evaluations. The module carries none; the examples and the evaluation evidence are in
`Minerva.Transition.AdapterHardExamples`.
-/

namespace Minerva.Transition.Adapter.Hard

open Turing

/-- One symbol of a response stream: a header (control, scanned symbol), or the pair of
the left and right tape symbols at one distance. -/
inductive Out (Q : Type) where
  | header (q : Q) (h : Bool)
  | pair (l r : Bool)
  deriving DecidableEq, Repr, Hashable

/-- The letters: a DATA input with the two local observations (`true` is a trigger) and
the two guessed outputs, and the three publications. -/
inductive Lt (Q : Type) where
  | data (a₁ a₂ : Bool) (b₁ b₂ : Out Q)
  | ok
  | pass
  | fail
  deriving DecidableEq, Repr, Hashable

/-- The DATA letters. -/
def Lt.isData {Q : Type} : Lt Q → Bool
  | .data .. => true
  | _ => false

/-- The inputs are the DATA letters. -/
def isInput {Q : Type} (l : Lt Q) : Prop := l.isData = true

section Response

/-- An adapter of the hard family: no initial view, delivery, or receipt data; the private
value of a Choose row is the local observation. -/
abbrev Adapter (Q : Type) (Mem : Type) := Transducer Mem Unit Unit Unit Bool (Out Q) Unit

variable {Q : Type} {Mem : Type}

/-- The memory after a waiting observation. -/
def waitStep (T : Adapter Q Mem) (m : Mem) : Mem := (T.choose m () false).2

/-- The memory at a trigger after `n` waiting observations. -/
def memAt (T : Adapter Q Mem) (n : ℕ) : Mem := (waitStep T)^[n] (T.init ())

/-- The response from memory `m`: the trigger output, then the outputs on waiting
observations. -/
def respondFrom (T : Adapter Q Mem) (m : Mem) : ℕ → Out Q
  | 0 => (T.choose m () true).1
  | k + 1 => (T.choose ((waitStep T)^[k] (T.choose m () true).2) () false).1

/-- The response of a lane to a trigger at time `n`, with waiting observations after it. -/
def response (T : Adapter Q Mem) (n : ℕ) : ℕ → Out Q := respondFrom T (memAt T n)

/-- The response factors through the memory at the trigger. It holds by definition,
because T reads only the private values of Choose rows. -/
theorem response_factorization (T : Adapter Q Mem) (n : ℕ) :
    response T n = respondFrom T (memAt T n) := rfl

end Response

section Source

variable {Q : Type} [DecidableEq Q] [Inhabited Q]

/-- The configuration stream: the header, then the left and right tape symbols by
distance. -/
def enc (c : TM0.Cfg Bool Q) : ℕ → Out Q
  | 0 => .header c.q c.Tape.head
  | n + 1 => .pair (c.Tape.left.nth n) (c.Tape.right.nth n)

/-- The total successor. It stutters at a halt. -/
def next (M : TM0.Machine Bool Q) (c : TM0.Cfg Bool Q) : TM0.Cfg Bool Q :=
  (TM0.step M c).getD c

/-- The configuration at time `n`. -/
def run (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) : TM0.Cfg Bool Q :=
  (next M)^[n] (TM0.init inp)

/-- The source first halts at time `t`. -/
def FirstHalt (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) : Prop :=
  (TM0.step M (run M inp t)).isNone = true ∧ ∀ s < t, (TM0.step M (run M inp s)).isSome = true

/-- A first halt at a given time is decidable. -/
instance FirstHalt.decidable (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    Decidable (FirstHalt M inp t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The state of the initial check: lane one triggers at round 0. -/
inductive ISt where
  | start
  | pos (k : ℕ)
  | off
  deriving DecidableEq, Repr, Hashable

/-- The state of the equal-trigger check. -/
inductive ESt where
  | pre
  | run
  | off
  deriving DecidableEq, Repr, Hashable

/-- The state of the adjacent-trigger check (lane two one round after lane one), with its
buffers. -/
inductive ASt (Q : Type) where
  | pre
  | wait (h : Out Q)
  | copy (p : Out Q)
  | r1 (h l : Bool)
  | r (x y : Bool)
  | l1 (h r : Bool)
  | l (x y : Bool)
  | off
  deriving DecidableEq, Repr, Hashable

/-- The forcing monitor D: the three checks in parallel. -/
structure DSt (Q : Type) where
  i : ISt
  e : ESt
  a : ASt Q
  deriving DecidableEq, Repr, Hashable

/-- The start of D. -/
def DSt.init : DSt Q := ⟨.start, .pre, .pre⟩

/-- One round of the initial check against the stream of `c₀`; the flag is a violation. -/
def iStep (c₀ : TM0.Cfg Bool Q) (bound : ℕ) : ISt → Bool → Out Q → ISt × Bool
  | .start, true, b => (.pos 1, b != enc c₀ 0)
  | .start, false, _ => (.off, false)
  | .pos k, false, b => (.pos (min (k + 1) bound), b != enc c₀ k)
  | .pos _, true, _ => (.off, false)
  | .off, _, _ => (.off, false)

/-- One round of the equal check. -/
def eStep : ESt → Bool → Bool → Out Q → Out Q → ESt × Bool
  | .pre, true, true, b₁, b₂ => (.run, b₁ != b₂)
  | .pre, false, false, _, _ => (.pre, false)
  | .run, false, false, b₁, b₂ => (.run, b₁ != b₂)
  | _, _, _, _, _ => (.off, false)

/-- One round of the successor check: write, right move, left move, halt. -/
def aStep (M : TM0.Machine Bool Q) : ASt Q → Bool → Bool → Out Q → Out Q → ASt Q × Bool
  | .pre, true, false, b₁, _ => (.wait b₁, false)
  | .pre, false, false, _, _ => (.pre, false)
  | .wait (.header q s), false, true, b₁, b₂ =>
    match M q s, b₁ with
    | none, _ => (.copy b₁, b₂ != .header q s)
    | some (q', .write s'), _ => (.copy b₁, b₂ != .header q' s')
    | some (q', .move .right), .pair l r => (.r1 s l, b₂ != .header q' r)
    | some (q', .move .left), .pair l r => (.l1 s r, b₂ != .header q' l)
    | some (_, .move _), .header _ _ => (.off, true)
  | .wait (.pair _ _), false, true, _, _ => (.off, true)
  | .copy p, false, false, b₁, b₂ => (.copy b₁, b₂ != p)
  | .r1 h l, false, false, .pair l' r', b₂ => (.r l l', b₂ != .pair h r')
  | .r x y, false, false, .pair l' r', b₂ => (.r y l', b₂ != .pair x r')
  | .l1 h r, false, false, .pair l' r', b₂ => (.l r r', b₂ != .pair l' h)
  | .l x y, false, false, .pair l' r', b₂ => (.l y r', b₂ != .pair l' x)
  | .r1 _ _, false, false, .header _ _, _ => (.off, true)
  | .r _ _, false, false, .header _ _, _ => (.off, true)
  | .l1 _ _, false, false, .header _ _, _ => (.off, true)
  | .l _ _, false, false, .header _ _, _ => (.off, true)
  | _, _, _, _, _ => (.off, false)

/-- One round of D on the observations and the guesses; the flag is a violation. -/
def dStep (M : TM0.Machine Bool Q) (inp : List Bool) (d : DSt Q) (a₁ a₂ : Bool) (b₁ b₂ : Out Q) :
    DSt Q × Bool :=
  let i := iStep (TM0.init inp) (inp.length + 1) d.i a₁ b₁
  let e := eStep d.e a₁ a₂ b₁ b₂
  let a := aStep M d.a a₁ a₂ b₁ b₂
  (⟨i.1, e.1, a.1⟩, i.2 || e.2 || a.2)

/-- The states of H: Live with D, a pending publication, and the absorbing modes P and F. -/
inductive HSt (Q : Type) where
  | await (d : DSt Q)
  | pub (d : DSt Q) (bad : Bool)
  | modeP
  | modeF
  | pubP
  | pubF
  deriving DecidableEq, Repr, Hashable

/-- The rows of H. A violation allows `pass` and `fail`. -/
def hNext (M : TM0.Machine Bool Q) (inp : List Bool) : HSt Q → Lt Q → Option (HSt Q)
  | .await d, .data a₁ a₂ b₁ b₂ =>
    let r := dStep M inp d a₁ a₂ b₁ b₂
    some (.pub r.1 r.2)
  | .pub d false, .ok => some (.await d)
  | .pub _ true, .pass => some .modeP
  | .pub _ true, .fail => some .modeF
  | .modeP, .data .. => some .pubP
  | .pubP, .pass => some .modeP
  | .modeF, .data .. => some .pubF
  | .pubF, .fail => some .modeF
  | _, _ => none

/-- The lane that C chooses by a silent row before the first input: dummy, one, or two. -/
inductive Lane where
  | dummy
  | one
  | two
  deriving DecidableEq, Repr, Hashable

/-- The private value that a lane gives to T. -/
def Lane.z : Lane → Bool → Bool → Bool
  | .two, _, a₂ => a₂
  | _, a₁, _ => a₁

/-- The guess that a lane compares with the output of T. -/
def Lane.guess {Q : Type} : Lane → Out Q → Out Q → Out Q
  | .two, _, b₂ => b₂
  | _, b₁, _ => b₁

/-- The verdict of a lane at a violation. -/
def Lane.verdict {Q : Type} : Lane → Bool → Lt Q
  | .dummy, _ => .fail
  | _, true => .pass
  | _, false => .fail

/-- The states of C: before the lane choice, Live per lane with D and the discrepancy
flag, the Choose state, a pending publication, and the modes. -/
inductive CSt (Q : Type) where
  | init
  | await (j : Lane) (d : DSt Q) (e : Bool)
  | sel (j : Lane) (d : DSt Q) (bad e z : Bool) (b : Out Q)
  | pub (j : Lane) (d : DSt Q) (bad e : Bool)
  | modeP
  | modeF
  | pubP
  | pubF
  deriving DecidableEq, Repr, Hashable

/-- The Letter rows of C. -/
def cNext (M : TM0.Machine Bool Q) (inp : List Bool) : CSt Q → Lt Q → Option (CSt Q)
  | .await j d e, .data a₁ a₂ b₁ b₂ =>
    let r := dStep M inp d a₁ a₂ b₁ b₂
    some (.sel j r.1 r.2 e (j.z a₁ a₂) (j.guess b₁ b₂))
  | .pub j d false e, .ok => some (.await j d e)
  | .pub j _ true e, l =>
    if l = j.verdict e then some (if l = .pass then .modeP else .modeF) else none
  | .modeP, .data .. => some .pubP
  | .pubP, .pass => some .modeP
  | .modeF, .data .. => some .pubF
  | .pubF, .fail => some .modeF
  | _, _ => none

/-- The Choose target of encoding `u`: the discrepancy flag records `u ≠ b`. -/
def cTarget (j : Lane) (d : DSt Q) (bad e : Bool) (b : Out Q) (u : Out Q) : CSt Q :=
  .pub j d bad (e || (j != .dummy && u != b))

/-- H as a canonical plant. -/
def canonical (M : TM0.Machine Bool Q) (inp : List Bool) : Canonical (HSt Q) (Lt Q) where
  letter p a q := hNext M inp p a = some q
  silent _ _ := False
  mark _ := none

/-- C as a candidate plant: three silent lane rows at the start, one Choose row per Choose
state, no Observe and no Receipt rows. -/
def plant (M : TM0.Machine Bool Q) (inp : List Bool) :
    Plant (CSt Q) (Lt Q) Unit Unit Bool (Out Q) Unit where
  letter p a q := cNext M inp p a = some q
  silent p q := p = .init ∧ ∃ j, q = .await j DSt.init false
  observe _ _ _ := False
  choose p _ z ts := ∃ j d bad e b, p = .sel j d bad e z b ∧ ts = cTarget j d bad e b
  receipt _ _ _ := False
  mark _ := none

/-- The one anchor. -/
def anchor : Anchor (HSt Q) (CSt Q) Unit := ⟨.await DSt.init, .init, ()⟩

/-- The hard instance of a source machine and an input. -/
def hardOf (M : TM0.Machine Bool Q) (inp : List Bool) :
    Instance (HSt Q) (CSt Q) (Lt Q) Unit Unit Bool (Out Q) Unit Unit where
  canonical := canonical M inp
  plant := plant M inp
  input := isInput
  legal a w x := isInput x ∧ ((canonical M inp).system isInput).Open a.canonical (w ++ [x])
  anchors := {anchor}

/-- The hard family: one instance per code, through a fixed machine and an input map. -/
def hard (U : TM0.Machine Bool Q) (inputOf : Nat.Partrec.Code → List Bool)
    (c : Nat.Partrec.Code) : Instance (HSt Q) (CSt Q) (Lt Q) Unit Unit Bool (Out Q) Unit Unit :=
  hardOf U (inputOf c)

/-! ## The configuration codec, the clock, and the run order -/

omit [DecidableEq Q] [Inhabited Q] in
/-- The configuration stream determines the configuration. -/
theorem enc_injective : Function.Injective (enc : TM0.Cfg Bool Q → ℕ → Out Q) := by
  rintro ⟨q, ⟨h, L, R⟩⟩ ⟨q', ⟨h', L', R'⟩⟩ he
  have h0 := congrFun he 0
  simp only [enc, Out.header.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hL : L = L' := ListBlank.ext fun n => by
    have hn := congrFun he (n + 1)
    simp only [enc, Out.pair.injEq] at hn
    exact hn.1
  have hR : R = R' := ListBlank.ext fun n => by
    have hn := congrFun he (n + 1)
    simp only [enc, Out.pair.injEq] at hn
    exact hn.2
  subst hL hR
  rfl

omit [DecidableEq Q] in
/-- Runs compose. -/
theorem run_add (M : TM0.Machine Bool Q) (inp : List Bool) (i k : ℕ) :
    run M inp (i + k) = (next M)^[k] (run M inp i) := by
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]

omit [DecidableEq Q] in
/-- A halted configuration stutters. -/
theorem next_of_halted {M : TM0.Machine Bool Q} {c : TM0.Cfg Bool Q}
    (h : (TM0.step M c).isNone = true) : next M c = c := by
  unfold next
  rw [Option.isNone_iff_eq_none.mp h]
  rfl

omit [DecidableEq Q] in
/-- A halted configuration stays. -/
theorem iterate_of_halted {M : TM0.Machine Bool Q} {c : TM0.Cfg Bool Q}
    (h : (TM0.step M c).isNone = true) (k : ℕ) : (next M)^[k] c = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, next_of_halted h]

omit [DecidableEq Q] in
/-- Distinctness before the first halt: the configurations at times `0` to `t` are
pairwise distinct. -/
theorem run_injOn {M : TM0.Machine Bool Q} {inp : List Bool} {t : ℕ} (ht : FirstHalt M inp t)
    {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : run M inp i = run M inp j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases Nat.lt_or_ge j i with h' | h'
    · exact (this hj hi h.symm h').symm
    · omega
  exfalso
  have key : run M inp (i + (t - j)) = run M inp t := by
    rw [run_add, h, ← run_add]
    congr 1
    omega
  have hs := ht.2 (i + (t - j)) (by omega)
  rw [key, Option.isSome_iff_ne_none] at hs
  exact hs (Option.isNone_iff_eq_none.mp ht.1)

/-- The source has halted by time `k`. -/
def haltedBy (M : TM0.Machine Bool Q) (inp : List Bool) (k : ℕ) : Bool :=
  (TM0.step M (run M inp k)).isNone

omit [DecidableEq Q] in
/-- Bounded halting is a first halt at or before the bound. -/
theorem haltedBy_iff {M : TM0.Machine Bool Q} {inp : List Bool} {k : ℕ} :
    haltedBy M inp k = true ↔ ∃ t ≤ k, FirstHalt M inp t := by
  constructor
  · intro hk
    have hex : ∃ t, (TM0.step M (run M inp t)).isNone = true := ⟨k, hk⟩
    refine ⟨Nat.find hex, Nat.find_min' hex hk, Nat.find_spec hex, fun s hs => ?_⟩
    have hn := Nat.find_min hex hs
    cases hc : TM0.step M (run M inp s) with
    | none => rw [hc] at hn; exact absurd rfl hn
    | some _ => rfl
  · rintro ⟨t, htk, ht⟩
    unfold haltedBy
    have : run M inp k = run M inp t := by
      rw [show k = t + (k - t) by omega, run_add, iterate_of_halted ht.1]
    rw [this]
    exact ht.1

/-! ## One lane of C x T and the run of H -/

section Lane

variable {Mem : Type}

/-- One letter on one lane of C x T: the Letter row, then the Choose row when the Letter row
reaches a Choose state. -/
def laneStep (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) (p : CSt Q × Mem)
    (a : Lt Q) : Option (CSt Q × Mem) :=
  match cNext M inp p.1 a with
  | some (.sel j d bad e z b) => some (cTarget j d bad e b (T.choose p.2 () z).1, (T.choose p.2 () z).2)
  | some c => some (c, p.2)
  | none => none

/-- The run of lane `j` on a word. -/
def laneRun (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) (j : Lane)
    (w : List (Lt Q)) : Option (CSt Q × Mem) :=
  w.foldlM (laneStep M inp T) (.await j DSt.init false, T.init ())

/-- One lane step extends a run of C x T by its letter. -/
theorem reach_laneStep {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {st p p' : CSt Q × Mem} {w : List (Lt Q)} {a : Lt Q}
    (hw : (product isInput (plant M inp) T).Reach st w p) (h : laneStep M inp T p a = some p') :
    (product isInput (plant M inp) T).Reach st (w ++ [a]) p' := by
  unfold laneStep at h
  split at h
  · rename_i j d bad e z b hc
    obtain rfl := Option.some.inj h.symm
    have hl : (product isInput (plant M inp) T).lts.step p (some a)
        (CSt.sel j d bad e z b, p.2) := ⟨hc, rfl⟩
    refine .silent (.letter hw hl) ?_
    exact Or.inr (Or.inr (Or.inl ⟨(), z, _, ⟨j, d, bad, e, b, rfl, rfl⟩, rfl, rfl⟩))
  · rename_i c _ hc
    obtain rfl := Option.some.inj h.symm
    have hl : (product isInput (plant M inp) T).lts.step p (some a) (c, p.2) := ⟨hc, rfl⟩
    exact .letter hw hl
  · exact absurd h (by simp)

/-- A fold of lane steps extends a run of C x T by its word. -/
theorem reach_foldlM {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {st : CSt Q × Mem} :
    ∀ (w w₀ : List (Lt Q)) (p₀ p : CSt Q × Mem), (product isInput (plant M inp) T).Reach st w₀ p₀ →
      w.foldlM (laneStep M inp T) p₀ = some p →
        (product isInput (plant M inp) T).Reach st (w₀ ++ w) p
  | [], w₀, p₀, p, h₀, h => by
    simp only [List.foldlM_nil, List.append_nil] at h ⊢
    obtain rfl := Option.some.inj h
    exact h₀
  | a :: w, w₀, p₀, p, h₀, h => by
    simp only [List.foldlM_cons] at h
    cases h₁ : laneStep M inp T p₀ a with
    | none => rw [h₁] at h; exact absurd h (by simp)
    | some p₁ =>
      rw [h₁] at h
      have := reach_foldlM w (w₀ ++ [a]) p₁ p (reach_laneStep h₀ h₁) h
      simpa using this

/-- Soundness of the lane reading: a lane run is a run of C x T from the anchor.
`laneRun_of_reach` gives the converse. -/
theorem open_of_laneRun {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {j : Lane} {w : List (Lt Q)} (h : (laneRun M inp T j w).isSome = true) :
    (product isInput (plant M inp) T).Open (anchor.start T) w := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  refine ⟨p, ?_⟩
  have h₀ : (product isInput (plant M inp) T).Reach (anchor.start T) []
      (.await j DSt.init false, T.init ()) :=
    .silent .nil (Or.inl ⟨⟨rfl, j, rfl⟩, rfl⟩)
  simpa using reach_foldlM w [] _ p h₀ hp

/-- The run of H on a word. -/
def hRun (M : TM0.Machine Bool Q) (inp : List Bool) (w : List (Lt Q)) : Option (HSt Q) :=
  w.foldlM (hNext M inp) (.await DSt.init)

/-- Soundness of the H reading: an `hRun` run is a run of H from the anchor.
`hRun_of_reach` gives the converse. -/
theorem open_of_hRun {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (h : (hRun M inp w).isSome = true) :
    ((canonical M inp).system isInput).Open anchor.canonical w := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  refine ⟨p, ?_⟩
  suffices ∀ (w w₀ : List (Lt Q)) (p₀ p : HSt Q),
      ((canonical M inp).system isInput).Reach anchor.canonical w₀ p₀ →
      w.foldlM (hNext M inp) p₀ = some p →
      ((canonical M inp).system isInput).Reach anchor.canonical (w₀ ++ w) p by
    simpa using this w [] _ p .nil hp
  intro w
  induction w with
  | nil => intro w₀ p₀ p h₀ h; simp only [List.foldlM_nil, List.append_nil] at h ⊢; exact Option.some.inj h ▸ h₀
  | cons a w ih =>
    intro w₀ p₀ p h₀ h
    simp only [List.foldlM_cons] at h
    cases h₁ : hNext M inp p₀ a with
    | none => rw [h₁] at h; exact absurd h (by simp)
    | some p₁ =>
      rw [h₁] at h
      simpa using ih (w₀ ++ [a]) p₁ p (.letter h₀ h₁) h

end Lane

/-- Lane completeness: the converse of `open_of_hRun` and `open_of_laneRun`. Every word
that H admits from the anchor is an `hRun` word, and every word that C x T admits from the
anchor is the word of some lane run. `laneComplete` proves it for each machine and input,
by an inversion of `Reach`: the only Silent rows leave `init`, each Choose row is alone at
its state, and T is deterministic. The evaluations of
`Minerva.Transition.AdapterHardExamples` read the languages of H and of C x T through
`hRun` and `laneRun`, so they rest on `laneComplete`. -/
def LaneComplete (M : TM0.Machine Bool Q) (inp : List Bool) : Prop :=
  (∀ w, ((canonical M inp).system isInput).Open anchor.canonical w →
      (hRun M inp w).isSome = true) ∧
    ∀ (Mem : Type) (T : Adapter Q Mem) (w : List (Lt Q)),
      (product isInput (plant M inp) T).Open (anchor.start T) w →
        ∃ j, (laneRun M inp T j w).isSome = true

/-! ## Lane completeness -/

section Complete

variable {Mem : Type}

/-- A fold in `Option` over `w ++ [a]` is the fold over `w`, then one step. -/
private theorem foldlM_concat {σ α : Type} (f : σ → α → Option σ) (s : σ) (w : List α) (a : α) :
    (w ++ [a]).foldlM f s = (w.foldlM f s).bind (f · a) := by
  induction w generalizing s with
  | nil => simp
  | cons b w ih =>
    simp only [List.cons_append, List.foldlM_cons]
    cases f s b <;> simp [ih]

/-- Completeness of the H reading: a run of H from the anchor is the `hRun` run of its word.
H has no Silent rows, and `hNext` is a function. -/
theorem hRun_of_reach {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)} {p : HSt Q}
    (h : ((canonical M inp).system isInput).Reach anchor.canonical w p) :
    hRun M inp w = some p := by
  induction h with
  | nil => rfl
  | silent _ hs _ => exact (hs : False).elim
  | letter _ hs ih =>
    simp only [hRun, foldlM_concat] at ih ⊢
    rw [ih]
    exact hs

/-- No Letter row leaves the start of C. -/
theorem cNext_init (M : TM0.Machine Bool Q) (inp : List Bool) (a : Lt Q) :
    cNext M inp .init a = none := by
  cases a <;> rfl

/-- No Letter row leaves a Choose state. -/
theorem cNext_sel (M : TM0.Machine Bool Q) (inp : List Bool) (j : Lane) (d : DSt Q)
    (bad e z : Bool) (b : Out Q) (a : Lt Q) : cNext M inp (.sel j d bad e z b) a = none := by
  cases a <;> rfl

/-- No Letter row enters the start of C. -/
private theorem cNext_ne_init (M : TM0.Machine Bool Q) (inp : List Bool) (c : CSt Q) (a : Lt Q) :
    cNext M inp c a ≠ some .init := by
  cases c <;> cases a <;> simp [cNext] <;> split <;> simp

/-- The Choose row of a Choose state, with T: the Choose target of the output of T, and the
next memory. Other states stay. -/
def settle (T : Adapter Q Mem) : CSt Q × Mem → CSt Q × Mem
  | (.sel j d bad e z b, m) => (cTarget j d bad e b (T.choose m () z).1, (T.choose m () z).2)
  | p => p

/-- A lane step is the Letter row, then `settle`. -/
theorem laneStep_eq (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem)
    (p : CSt Q × Mem) (a : Lt Q) :
    laneStep M inp T p a = (cNext M inp p.1 a).map fun c => settle T (c, p.2) := by
  rcases h : cNext M inp p.1 a with _ | c
  · simp [laneStep, h]
  · cases c <;> simp [laneStep, h, settle]

/-- The non-Letter steps of C x T: the lane choice at the start keeps the memory, and the
step at a Choose state is `settle`. C has no Observe and no Receipt rows. -/
theorem silentProduct_plant {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p q : CSt Q × Mem} :
    silentProduct (plant M inp) T p q ↔
      (p.1 = .init ∧ ∃ j, q = (.await j DSt.init false, p.2)) ∨
        ∃ j d bad e z b, p.1 = .sel j d bad e z b ∧ q = settle T p := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  constructor
  · rintro (⟨⟨hp, j, hq⟩, hm⟩ | ⟨_, hd, _⟩ | ⟨⟨⟩, z, ts, ⟨j, d, bad, e, b, hp, rfl⟩, hq₁, hq₂⟩ |
        ⟨_, hr, _⟩)
    · exact Or.inl ⟨hp, j, by simp_all⟩
    · exact hd.elim
    · simp only at hp hq₁ hq₂
      subst hp hq₁ hq₂
      exact Or.inr ⟨j, d, bad, e, z, b, rfl, rfl⟩
    · exact hr.elim
  · rintro (⟨hp, j, hq⟩ | ⟨j, d, bad, e, z, b, hp, hq⟩)
    · simp only [Prod.mk.injEq] at hp hq
      exact Or.inl ⟨⟨hp, j, hq.1⟩, hq.2⟩
    · simp only at hp
      subst hp
      exact Or.inr (Or.inr (Or.inl ⟨(), z, _, ⟨j, d, bad, e, b, rfl, rfl⟩, by rw [hq]; rfl,
        by rw [hq]; rfl⟩))

/-- A lane run on `w ++ [a]` is the lane run on `w`, then one lane step. -/
theorem laneRun_concat (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) (j : Lane)
    (w : List (Lt Q)) (a : Lt Q) :
    laneRun M inp T j (w ++ [a]) = (laneRun M inp T j w).bind (laneStep M inp T · a) :=
  foldlM_concat _ _ w a

/-- A lane step does not enter the start of C. -/
private theorem laneStep_ne_init {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {s p : CSt Q × Mem} {a : Lt Q} (h : laneStep M inp T s a = some p) : p.1 ≠ .init := by
  rw [laneStep_eq] at h
  rcases hc : cNext M inp s.1 a with _ | c
  · simp [hc] at h
  · simp only [hc, Option.map_some, Option.some.injEq] at h
    subst h
    cases c with
    | init => exact absurd hc (cNext_ne_init M inp _ a)
    | sel => simp [settle, cTarget]
    | _ => simp [settle]

/-- A lane run does not end at the start of C. -/
private theorem laneRun_ne_init {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {j : Lane} {w : List (Lt Q)} {p : CSt Q × Mem} (h : laneRun M inp T j w = some p) :
    p.1 ≠ .init := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    simp only [laneRun, List.foldlM_nil] at h
    cases h
    simp
  | append_singleton w a _ =>
    rw [laneRun_concat] at h
    rcases h₀ : laneRun M inp T j w with _ | s
    · simp [h₀] at h
    · simp only [h₀, Option.bind_some] at h
      exact laneStep_ne_init h

/-- The inversion of a run of C x T from the anchor: a run on `w` to `p` is at the start with
`w = []`, or some lane runs `w` to `settle T p`. The only Silent rows leave `init`, each Choose
row is alone at its state, and T is deterministic. -/
theorem laneRun_of_reach {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {w : List (Lt Q)} {p : CSt Q × Mem}
    (h : (product isInput (plant M inp) T).Reach (anchor.start T) w p) :
    (w = [] ∧ p = (.init, T.init ())) ∨ ∃ j, laneRun M inp T j w = some (settle T p) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @silent w p q h₀ hs ih =>
    rcases silentProduct_plant.mp hs with ⟨hp, j, rfl⟩ | ⟨j', d, bad, e, z, b, hp, rfl⟩ <;>
      obtain ⟨p₁, p₂⟩ := p <;> simp only at hp <;> subst hp
    · rcases ih with ⟨rfl, h'⟩ | ⟨j', hj⟩
      · simp only [Prod.mk.injEq] at h'
        rw [h'.2]
        exact Or.inr ⟨j, rfl⟩
      · exact absurd rfl (laneRun_ne_init hj)
    · rcases ih with ⟨-, h'⟩ | ⟨j, hj⟩
      · simp at h'
      · exact Or.inr ⟨j, by rw [hj]; rfl⟩
  | @letter w a p q h₀ hs ih =>
    obtain ⟨p₁, m⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    obtain ⟨hc, hm⟩ := hs
    change cNext M inp p₁ a = some q₁ at hc
    change q₂ = m at hm
    subst hm
    rcases ih with ⟨-, h'⟩ | ⟨j, hj⟩
    · simp only [Prod.mk.injEq] at h'
      rw [h'.1, cNext_init] at hc
      cases hc
    · refine Or.inr ⟨j, ?_⟩
      have hp : settle T (p₁, q₂) = (p₁, q₂) := by
        cases p₁ with
        | sel => rw [cNext_sel] at hc; cases hc
        | _ => rfl
      rw [hp] at hj
      rw [laneRun_concat, hj, Option.bind_some, laneStep_eq]
      simp [hc]

/-- Lane completeness for each machine and input. `hRun_of_reach` gives the H half, and
`laneRun_of_reach` gives the C x T half; any lane runs the empty word. -/
theorem laneComplete (M : TM0.Machine Bool Q) (inp : List Bool) : LaneComplete M inp := by
  refine ⟨fun w ⟨p, hp⟩ => ?_, fun Mem T w ⟨p, hp⟩ => ?_⟩
  · rw [hRun_of_reach hp]
    rfl
  · rcases laneRun_of_reach hp with ⟨rfl, -⟩ | ⟨j, hj⟩
    · exact ⟨.dummy, rfl⟩
    · exact ⟨j, by rw [hj]; rfl⟩

/-- The open language of H from the anchor is the domain of `hRun`. -/
theorem open_canonical_iff {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)} :
    ((canonical M inp).system isInput).Open anchor.canonical w ↔ (hRun M inp w).isSome = true :=
  ⟨(laneComplete M inp).1 w, open_of_hRun⟩

/-- The open language of C x T from the anchor is the union of the domains of the lane runs. -/
theorem open_product_iff {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {w : List (Lt Q)} :
    (product isInput (plant M inp) T).Open (anchor.start T) w ↔
      ∃ j, (laneRun M inp T j w).isSome = true :=
  ⟨(laneComplete M inp).2 Mem T w, fun ⟨_, h⟩ => open_of_laneRun h⟩

end Complete

/-! ## The lane invariant -/

section Invariant

variable {Mem : Type}

/-- The private values of lane `j` on a word: `j.z a₁ a₂` for each DATA letter
`data a₁ a₂ b₁ b₂`, in order. -/
def Lane.values (j : Lane) (w : List (Lt Q)) : List Bool :=
  w.filterMap fun
    | .data a₁ a₂ _ _ => some (j.z a₁ a₂)
    | _ => none

/-- The memory of T after the private values of lane `j` on `w`: the fold of `T.choose` from
the initial memory. -/
def memOf (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) : Mem :=
  (j.values w).foldl (fun m z => (T.choose m () z).2) (T.init ())

/-- One letter for D: a DATA letter is one round of D, with the violation flag of the round.
Other letters keep the state and the flag. -/
def monitorStep (M : TM0.Machine Bool Q) (inp : List Bool) (s : DSt Q × Bool) :
    Lt Q → DSt Q × Bool
  | .data a₁ a₂ b₁ b₂ => dStep M inp s.1 a₁ a₂ b₁ b₂
  | _ => s

/-- The run of D over the DATA letters of `w` from `DSt.init`, with the violation flag of the
last round (`false` before the first round). It does not depend on the lane or on T. -/
def monitorOf (M : TM0.Machine Bool Q) (inp : List Bool) (w : List (Lt Q)) : DSt Q × Bool :=
  w.foldl (monitorStep M inp) (DSt.init, false)

/-- One letter of the discrepancy check of lane `j`, on a memory and a flag. On a DATA letter,
T reads the private value of the lane, and the flag records an output of T that differs from
the guess of the lane. The dummy lane records no discrepancy. Other letters keep both. -/
def flagStep (T : Adapter Q Mem) (j : Lane) (s : Mem × Bool) : Lt Q → Mem × Bool
  | .data a₁ a₂ b₁ b₂ =>
    let r := T.choose s.1 () (j.z a₁ a₂)
    (r.2, s.2 || (j != .dummy && r.1 != j.guess b₁ b₂))
  | _ => s

/-- The discrepancy flag of lane `j` after `w`: for `j ≠ .dummy`, some output of T along the
private values of the lane differs from the guess `j.guess b₁ b₂` of its round. -/
def flagOf (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) : Bool :=
  (w.foldl (flagStep T j) (T.init (), false)).2

omit [Inhabited Q] in
/-- The memory component of the fold of `flagStep` is `memOf`. -/
theorem flagStep_foldl_fst (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) :
    (w.foldl (flagStep T j) (T.init (), false)).1 = memOf T j w := by
  suffices ∀ s, (w.foldl (flagStep T j) s).1 =
      (j.values w).foldl (fun m z => (T.choose m () z).2) s.1 from this _
  induction w with
  | nil => intro s; rfl
  | cons a w ih =>
    intro s
    cases a <;> simp [flagStep, Lane.values, ih]

omit [Inhabited Q] in
/-- `memOf` on `w ++ [l]` is one `flagStep` from the memory and the flag on `w`. -/
theorem memOf_concat (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) (l : Lt Q) :
    memOf T j (w ++ [l]) = (flagStep T j (memOf T j w, flagOf T j w) l).1 := by
  rw [← flagStep_foldl_fst, ← flagStep_foldl_fst, flagOf]
  simp [List.foldl_append]

omit [Inhabited Q] in
/-- `flagOf` on `w ++ [l]` is one `flagStep` from the memory and the flag on `w`. -/
theorem flagOf_concat (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) (l : Lt Q) :
    flagOf T j (w ++ [l]) = (flagStep T j (memOf T j w, flagOf T j w) l).2 := by
  rw [← flagStep_foldl_fst, flagOf, flagOf]
  simp [List.foldl_append]

/-- `monitorOf` on `w ++ [l]` is one `monitorStep` from its value on `w`. -/
theorem monitorOf_concat (M : TM0.Machine Bool Q) (inp : List Bool) (w : List (Lt Q))
    (l : Lt Q) : monitorOf M inp (w ++ [l]) = monitorStep M inp (monitorOf M inp w) l := by
  simp [monitorOf, List.foldl_append]

omit [DecidableEq Q] [Inhabited Q] in
/-- A verdict is `pass` or `fail`. -/
private theorem verdict_cases (j : Lane) (e : Bool) :
    j.verdict e = (.pass : Lt Q) ∨ j.verdict e = (.fail : Lt Q) := by
  cases j <;> cases e <;> simp [Lane.verdict]

/-- The lane invariant before the verdict, as an implication on words with no `pass` and no
`fail`. Let lane `j` run such a word `w` to `(c, m)`. Then `m = memOf T j w`. After a DATA
letter, `c` is the pending publication `.pub j d bad e`; on the empty word and after `ok`,
`c` is the Live state `.await j d e`. Here `(d, bad) = monitorOf M inp w` and
`e = flagOf T j w`. A forcing induction extends `w` by one letter with `laneRun_concat` and
the `_concat` lemmas of the three folds; `laneRun_tail` covers the verdict and the letters
after it. -/
theorem laneRun_live {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} {j : Lane}
    {w : List (Lt Q)} {c : CSt Q} {m : Mem} (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail)
    (h : laneRun M inp T j w = some (c, m)) :
    m = memOf T j w ∧
      c = if w.getLast?.any Lt.isData then
        .pub j (monitorOf M inp w).1 (monitorOf M inp w).2 (flagOf T j w)
      else .await j (monitorOf M inp w).1 (flagOf T j w) := by
  induction w using List.reverseRecOn generalizing c m with
  | nil =>
    simp only [laneRun, List.foldlM_nil] at h
    cases h
    simp [memOf, Lane.values, monitorOf, flagOf, DSt.init]
  | append_singleton w a ih =>
    have hw' : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail := fun l hl => hw l (List.mem_append_left _ hl)
    have ha := hw a (by simp)
    rw [laneRun_concat] at h
    rcases h₀ : laneRun M inp T j w with _ | ⟨c₀, m₀⟩
    · simp [h₀] at h
    simp only [h₀, Option.bind_some] at h
    obtain ⟨rfl, hc₀⟩ := ih hw' h₀
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      split at hc₀ <;> subst hc₀
      · rcases hb : (monitorOf M inp w).2
        · simp [hb, laneStep, cNext] at h
        · rcases verdict_cases (Q := Q) j (flagOf T j w) with hv | hv <;>
            simp [hb, hv, laneStep, cNext] at h
      · simp only [laneStep, cNext, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [memOf_concat, flagOf_concat, monitorOf_concat, flagStep, monitorStep, cTarget,
          Lt.isData]
    | ok =>
      split at hc₀ <;> subst hc₀
      · rcases hb : (monitorOf M inp w).2
        · simp only [hb, laneStep, cNext, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [memOf_concat, flagOf_concat, monitorOf_concat, flagStep, monitorStep, Lt.isData]
        · rcases verdict_cases (Q := Q) j (flagOf T j w) with hv | hv <;>
            simp [hb, hv, laneStep, cNext] at h
      · simp [laneStep, cNext] at h
    | pass => exact absurd rfl ha.1
    | fail => exact absurd rfl ha.2

/-- From a mode state, a fold of lane steps keeps the memory and ends at a mode state. -/
private theorem foldlM_mode {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} :
    ∀ (v : List (Lt Q)) (s p : CSt Q × Mem),
      (s.1 = .modeP ∨ s.1 = .modeF ∨ s.1 = .pubP ∨ s.1 = .pubF) →
      v.foldlM (laneStep M inp T) s = some p →
      p.2 = s.2 ∧ (p.1 = .modeP ∨ p.1 = .modeF ∨ p.1 = .pubP ∨ p.1 = .pubF)
  | [], s, p, hs, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨rfl, hs⟩
  | a :: v, ⟨c, m⟩, p, hs, h => by
    simp only [List.foldlM_cons] at h
    rcases h₁ : laneStep M inp T (c, m) a with _ | s'
    · simp [h₁] at h
    · simp only [h₁, Option.bind_eq_bind, Option.bind_some] at h
      have hs' : s'.2 = m ∧ (s'.1 = .modeP ∨ s'.1 = .modeF ∨ s'.1 = .pubP ∨ s'.1 = .pubF) := by
        simp only at hs
        rcases hs with rfl | rfl | rfl | rfl <;> cases a <;> simp [laneStep, cNext] at h₁ <;>
          subst h₁ <;> simp
      obtain ⟨h₂, h₃⟩ := foldlM_mode v s' p hs'.2 h
      exact ⟨h₂.trans hs'.1, h₃⟩

/-- The lane invariant at and after the verdict. Let `u` have no `pass` and no `fail`, let `l`
be `pass` or `fail`, and let lane `j` run `u ++ l :: v` to `(c, m)`. Then D finds a violation
in the last round of `u`, lane `j` runs `u` to its pending publication, and `l` is the verdict
of the lane on `flagOf T j u`. After the verdict, the lane is in a mode state, which has no
state of D and no flag, and T reads no private value: `m = memOf T j u`. -/
theorem laneRun_tail {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} {j : Lane}
    {u v : List (Lt Q)} {l : Lt Q} {c : CSt Q} {m : Mem} (hu : ∀ x ∈ u, x ≠ .pass ∧ x ≠ .fail)
    (hl : l = .pass ∨ l = .fail) (h : laneRun M inp T j (u ++ l :: v) = some (c, m)) :
    (monitorOf M inp u).2 = true ∧
      laneRun M inp T j u = some (.pub j (monitorOf M inp u).1 true (flagOf T j u), memOf T j u) ∧
      l = j.verdict (flagOf T j u) ∧ m = memOf T j u ∧
      (c = .modeP ∨ c = .modeF ∨ c = .pubP ∨ c = .pubF) := by
  rw [laneRun, List.foldlM_append, ← laneRun] at h
  rcases h₀ : laneRun M inp T j u with _ | ⟨c₀, m₀⟩
  · simp [h₀] at h
  simp only [h₀, List.foldlM_cons, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨rfl, hc₀⟩ := laneRun_live hu h₀
  rcases h₁ : laneStep M inp T (c₀, memOf T j u) l with _ | s₁
  · simp [h₁] at h
  simp only [h₁, Option.bind_some] at h
  split at hc₀ <;> subst hc₀
  · rcases hb : (monitorOf M inp u).2
    · rcases hl with rfl | rfl <;> simp [hb, laneStep, cNext] at h₁
    · simp only [hb, laneStep_eq, cNext] at h₁
      by_cases hv : l = j.verdict (flagOf T j u)
      · rw [if_pos hv, Option.map_some, Option.some.injEq] at h₁
        subst h₁
        have hs : settle T ((if l = .pass then CSt.modeP else .modeF), memOf T j u) =
            ((if l = .pass then CSt.modeP else .modeF), memOf T j u) := by
          split <;> rfl
        rw [hs] at h
        obtain ⟨h₂, h₃⟩ := foldlM_mode v _ (c, m) (by split <;> simp) h
        exact ⟨rfl, rfl, hv, h₂, h₃⟩
      · rw [if_neg hv] at h₁
        simp at h₁
  · rcases hl with rfl | rfl <;> simp [laneStep, cNext] at h₁

end Invariant

/-- The fragment fields for the whole family, with the uniform bound 1. Hypothesis:
`Finite Q`. With an infinite control type, the guesses range over an infinite alphabet, and
H has infinitely many reachable states (`finite_reach_canonical_iff`). `hardInstanceShape`
in `Minerva.Transition.AdapterWitness` proves it under `Finite Q`. -/
def HardInstanceShape [Finite Q] : Prop :=
  ∀ (M : TM0.Machine Bool Q) (inp : List Bool), HardShape (hardOf M inp) 1

/-! ## The obligations, as propositions -/

/-- Forced response: every good adapter of the hard instance answers a lane-one trigger at
time `n` with the configuration stream of the source at time `n`. Hypothesis:
`(hardOf M inp).Good T`. `forcedResponse` in `Minerva.Transition.AdapterForcing` proves it,
through `laneComplete`, the lane invariant (`laneRun_tail`), and the correctness of D over
TM0 tapes. -/
def ForcedResponse (M : TM0.Machine Bool Q) (inp : List Bool) : Prop :=
  ∀ m (T : Adapter Q (Fin m)), (hardOf M inp).Good T → ∀ n, response T n = enc (run M inp n)

/-- Finite completion: a first halt gives a finite exact adapter. Hypothesis:
`FirstHalt M inp t`. `haltingWitness` in `Minerva.Transition.AdapterWitness` proves it with
the trace adapter of the source: `(t + 1) * (K + 2)` memories, where `K` bounds the tapes up
to time `t`. -/
def HaltingWitness (M : TM0.Machine Bool Q) (inp : List Bool) : Prop :=
  ∀ t, FirstHalt M inp t → (hardOf M inp).FiniteExact

/-- The first source premise of `TheoremN`: `U` on `inputOf c` first halts at some time
exactly when `c` halts on input 0. `SourceExists` states that some source satisfies it. -/
def Universal (U : TM0.Machine Bool Q) (inputOf : Nat.Partrec.Code → List Bool) : Prop :=
  ∀ c : Nat.Partrec.Code, (c.eval 0).Dom ↔ ∃ t, FirstHalt U (inputOf c) t

/-- The second source premise of `TheoremN`: the bounded clock `haltedBy` is computable in
the code and the bound. -/
def ClockComputable (U : TM0.Machine Bool Q) (inputOf : Nat.Partrec.Code → List Bool) : Prop :=
  Computable₂ fun (c : Nat.Partrec.Code) (k : ℕ) => haltedBy U (inputOf c) k

/-- The cardinality step of Repair A: a forced response makes the trigger memories at times
`0` to `t` pairwise distinct, so a good adapter has at least `t + 1` memories. -/
theorem lower_of_forced {M : TM0.Machine Bool Q} {inp : List Bool} {t m : ℕ}
    {T : Adapter Q (Fin m)} (hF : ForcedResponse M inp) (ht : FirstHalt M inp t)
    (hT : (hardOf M inp).Good T) : t + 1 ≤ m := by
  have hinj : Function.Injective fun n : Fin (t + 1) => memAt T n := by
    intro a b hab
    have hr : response T a = response T b := by
      simp only [response]
      exact congrArg (respondFrom T) hab
    rw [hF m T hT, hF m T hT] at hr
    exact Fin.ext (run_injOn ht (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2)
      (enc_injective hr))
  simpa using Fintype.card_le_of_injective _ hinj

/-- The Repair A premises for the hard family, from the source premises and the two
families of propositions `HaltingWitness` and `ForcedResponse`. -/
def repairA (U : TM0.Machine Bool Q) (inputOf : Nat.Partrec.Code → List Bool)
    (hU : Universal U inputOf) (hC : ClockComputable U inputOf)
    (hW : ∀ c, HaltingWitness U (inputOf c)) (hF : ∀ c, ForcedResponse U (inputOf c)) :
    RepairA (hard U inputOf) 0 where
  halts c := (c.eval 0).Dom
  undecidable := ComputablePred.halting_problem 0
  firstHalt c t := FirstHalt U (inputOf c) t
  halts_iff := hU
  within c k := haltedBy U (inputOf c) k
  within_computable := hC
  within_spec _ _ := haltedBy_iff
  witness c t ht := hW c t ht
  lower c _ _ _ ht hT := lower_of_forced (hF c) ht hT

/-- Theorem N for the hard family of one source, from the source premises and the two
families of propositions `HaltingWitness` and `ForcedResponse`. -/
theorem noComputableCutoff_of_owed {U : TM0.Machine Bool Q}
    {inputOf : Nat.Partrec.Code → List Bool} (hU : Universal U inputOf)
    (hC : ClockComputable U inputOf) (hW : ∀ c, HaltingWitness U (inputOf c))
    (hF : ∀ c, ForcedResponse U (inputOf c)) : NoComputableCutoff (hard U inputOf) :=
  (repairA U inputOf hU hC hW hF).noComputableCutoff

end Source

/-! ## Theorem N and its assembly -/

/-- Theorem N over the generic model: for every source that realizes the halting problem
with a computable clock, the hard family has no computable memory cutoff. Hypotheses:
`Universal U inputOf` and `ClockComputable U inputOf`. `theoremN_of` derives it from
`HaltingWitnessAll` and `ForcedResponseAll`, and `theoremN` in
`Minerva.Transition.AdapterWitness` proves it. Its content rests on `SourceExists`, and
`sourceExists` in `Minerva.Transition.AdapterSource` proves it. -/
def TheoremN : Prop :=
  ∀ (Q : Type) [DecidableEq Q] [Inhabited Q] (U : TM0.Machine Bool Q)
    (inputOf : Nat.Partrec.Code → List Bool),
    Universal U inputOf → ClockComputable U inputOf → NoComputableCutoff (hard U inputOf)

/-- The first-halt memory lower bound, with `δ = 0`: every good adapter of the hard
instance of a source that first halts at `t` has at least `t + 1` memories. Hypotheses:
`FirstHalt M inp t` and `(hardOf M inp).Good T`. `firstHaltMemoryLowerBound_of` derives it
from `ForcedResponseAll`, and `firstHaltMemoryLowerBound` in
`Minerva.Transition.AdapterForcing` proves it. Some sources attain the bound and some do not;
see `Minerva.Transition.AdapterHardExamples`. -/
def FirstHaltMemoryLowerBound : Prop :=
  ∀ (Q : Type) [DecidableEq Q] [Inhabited Q] (M : TM0.Machine Bool Q) (inp : List Bool)
    (t m : ℕ) (T : Adapter Q (Fin m)), FirstHalt M inp t → (hardOf M inp).Good T → t + 1 ≤ m

/-- Forced response for every machine and input. `forcedResponseAll` in
`Minerva.Transition.AdapterForcing` proves it. -/
def ForcedResponseAll : Prop :=
  ∀ (Q : Type) [DecidableEq Q] [Inhabited Q] (M : TM0.Machine Bool Q) (inp : List Bool),
    ForcedResponse M inp

/-- Finite completion for every machine and input. `haltingWitnessAll` in
`Minerva.Transition.AdapterWitness` proves it. -/
def HaltingWitnessAll : Prop :=
  ∀ (Q : Type) [DecidableEq Q] [Inhabited Q] (M : TM0.Machine Bool Q) (inp : List Bool),
    HaltingWitness M inp

/-- A source for Theorem N exists: some TM0 machine over `Bool` and some input map satisfy
`Universal` and `ClockComputable`. Without a source, `TheoremN` holds with no content.
`sourceExists` in `Minerva.Transition.AdapterSource` proves it, with a finite control type.
The Mathlib chain for a universal machine ends at TM0 over a finite alphabet that is not
`Bool`; that proof inserts a block code into `Bool` (`TM1to1`) before the last step. -/
def SourceExists : Prop :=
  ∃ (Q : Type) (_ : DecidableEq Q) (_ : Inhabited Q) (U : TM0.Machine Bool Q)
    (inputOf : Nat.Partrec.Code → List Bool), Universal U inputOf ∧ ClockComputable U inputOf

/-- The assembly of the lower bound: `ForcedResponseAll` gives `FirstHaltMemoryLowerBound`
through `lower_of_forced`. -/
theorem firstHaltMemoryLowerBound_of (hF : ForcedResponseAll) : FirstHaltMemoryLowerBound :=
  fun _ _ _ M inp _ _ _ ht hT => lower_of_forced (hF _ M inp) ht hT

/-- The assembly of Theorem N: `HaltingWitnessAll` and `ForcedResponseAll` give `TheoremN`
through the Repair A assembly. -/
theorem theoremN_of (hW : HaltingWitnessAll) (hF : ForcedResponseAll) : TheoremN :=
  fun _ _ _ U inputOf hU hC =>
    noComputableCutoff_of_owed hU hC (fun c => hW _ U (inputOf c)) (fun c => hF _ U (inputOf c))

end Minerva.Transition.Adapter.Hard

/-- info: 'Minerva.Transition.Adapter.Hard.Out' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Out

/-- info: 'Minerva.Transition.Adapter.Hard.Lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lt

/-- info: 'Minerva.Transition.Adapter.Hard.Lt.isData' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lt.isData

/-- info: 'Minerva.Transition.Adapter.Hard.isInput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.isInput

/-- info: 'Minerva.Transition.Adapter.Hard.Adapter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Adapter

/-- info: 'Minerva.Transition.Adapter.Hard.waitStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.waitStep

/-- info: 'Minerva.Transition.Adapter.Hard.memAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memAt

/-- info: 'Minerva.Transition.Adapter.Hard.respondFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.respondFrom

/-- info: 'Minerva.Transition.Adapter.Hard.response' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.response

/-- info: 'Minerva.Transition.Adapter.Hard.response_factorization' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.response_factorization

/-- info: 'Minerva.Transition.Adapter.Hard.enc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.enc

/-- info: 'Minerva.Transition.Adapter.Hard.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.next

/-- info: 'Minerva.Transition.Adapter.Hard.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.run

/-- info: 'Minerva.Transition.Adapter.Hard.FirstHalt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.FirstHalt

/-- info: 'Minerva.Transition.Adapter.Hard.FirstHalt.decidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.FirstHalt.decidable

/-- info: 'Minerva.Transition.Adapter.Hard.ISt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ISt

/-- info: 'Minerva.Transition.Adapter.Hard.ESt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ESt

/-- info: 'Minerva.Transition.Adapter.Hard.ASt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ASt

/-- info: 'Minerva.Transition.Adapter.Hard.DSt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.DSt

/-- info: 'Minerva.Transition.Adapter.Hard.DSt.init' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.DSt.init

/-- info: 'Minerva.Transition.Adapter.Hard.iStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iStep

/-- info: 'Minerva.Transition.Adapter.Hard.eStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eStep

/-- info: 'Minerva.Transition.Adapter.Hard.aStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep

/-- info: 'Minerva.Transition.Adapter.Hard.dStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.dStep

/-- info: 'Minerva.Transition.Adapter.Hard.HSt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HSt

/-- info: 'Minerva.Transition.Adapter.Hard.hNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hNext

/-- info: 'Minerva.Transition.Adapter.Hard.Lane' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.z' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.z

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.guess' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.guess

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.verdict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.verdict

/-- info: 'Minerva.Transition.Adapter.Hard.CSt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.CSt

/-- info: 'Minerva.Transition.Adapter.Hard.cNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cNext

/-- info: 'Minerva.Transition.Adapter.Hard.cTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cTarget

/-- info: 'Minerva.Transition.Adapter.Hard.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.canonical

/-- info: 'Minerva.Transition.Adapter.Hard.plant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plant

/-- info: 'Minerva.Transition.Adapter.Hard.anchor' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.anchor

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf

/-- info: 'Minerva.Transition.Adapter.Hard.hard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hard

/-- info: 'Minerva.Transition.Adapter.Hard.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.enc_injective

/-- info: 'Minerva.Transition.Adapter.Hard.run_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.run_add

/-- info: 'Minerva.Transition.Adapter.Hard.next_of_halted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.next_of_halted

/-- info: 'Minerva.Transition.Adapter.Hard.iterate_of_halted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iterate_of_halted

/-- info: 'Minerva.Transition.Adapter.Hard.run_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.run_injOn

/-- info: 'Minerva.Transition.Adapter.Hard.haltedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.haltedBy

/-- info: 'Minerva.Transition.Adapter.Hard.haltedBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.haltedBy_iff

/-- info: 'Minerva.Transition.Adapter.Hard.laneStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneStep

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun

/-- info: 'Minerva.Transition.Adapter.Hard.reach_laneStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reach_laneStep

/-- info: 'Minerva.Transition.Adapter.Hard.reach_foldlM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reach_foldlM

/-- info: 'Minerva.Transition.Adapter.Hard.open_of_laneRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.open_of_laneRun

/-- info: 'Minerva.Transition.Adapter.Hard.hRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun

/-- info: 'Minerva.Transition.Adapter.Hard.open_of_hRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.open_of_hRun

/-- info: 'Minerva.Transition.Adapter.Hard.LaneComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.LaneComplete

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_of_reach

/-- info: 'Minerva.Transition.Adapter.Hard.cNext_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cNext_init

/-- info: 'Minerva.Transition.Adapter.Hard.cNext_sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cNext_sel

/-- info: 'Minerva.Transition.Adapter.Hard.settle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.settle

/-- info: 'Minerva.Transition.Adapter.Hard.laneStep_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneStep_eq

/-- info: 'Minerva.Transition.Adapter.Hard.silentProduct_plant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.silentProduct_plant

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_concat

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_of_reach

/-- info: 'Minerva.Transition.Adapter.Hard.laneComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneComplete

/-- info: 'Minerva.Transition.Adapter.Hard.open_canonical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.open_canonical_iff

/-- info: 'Minerva.Transition.Adapter.Hard.open_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.open_product_iff

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.values' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.values

/-- info: 'Minerva.Transition.Adapter.Hard.memOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf

/-- info: 'Minerva.Transition.Adapter.Hard.monitorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitorStep

/-- info: 'Minerva.Transition.Adapter.Hard.monitorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitorOf

/-- info: 'Minerva.Transition.Adapter.Hard.flagStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flagStep

/-- info: 'Minerva.Transition.Adapter.Hard.flagOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flagOf

/-- info: 'Minerva.Transition.Adapter.Hard.flagStep_foldl_fst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flagStep_foldl_fst

/-- info: 'Minerva.Transition.Adapter.Hard.memOf_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf_concat

/-- info: 'Minerva.Transition.Adapter.Hard.flagOf_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flagOf_concat

/-- info: 'Minerva.Transition.Adapter.Hard.monitorOf_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitorOf_concat

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_live

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_tail

/-- info: 'Minerva.Transition.Adapter.Hard.HardInstanceShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HardInstanceShape

/-- info: 'Minerva.Transition.Adapter.Hard.ForcedResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ForcedResponse

/-- info: 'Minerva.Transition.Adapter.Hard.HaltingWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HaltingWitness

/-- info: 'Minerva.Transition.Adapter.Hard.Universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Universal

/-- info: 'Minerva.Transition.Adapter.Hard.ClockComputable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ClockComputable

/-- info: 'Minerva.Transition.Adapter.Hard.lower_of_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lower_of_forced

/-- info: 'Minerva.Transition.Adapter.Hard.repairA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.repairA

/-- info: 'Minerva.Transition.Adapter.Hard.noComputableCutoff_of_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.noComputableCutoff_of_owed

/-- info: 'Minerva.Transition.Adapter.Hard.TheoremN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.TheoremN

/-- info: 'Minerva.Transition.Adapter.Hard.FirstHaltMemoryLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.FirstHaltMemoryLowerBound

/-- info: 'Minerva.Transition.Adapter.Hard.ForcedResponseAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ForcedResponseAll

/-- info: 'Minerva.Transition.Adapter.Hard.HaltingWitnessAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HaltingWitnessAll

/-- info: 'Minerva.Transition.Adapter.Hard.SourceExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.SourceExists

/-- info: 'Minerva.Transition.Adapter.Hard.firstHaltMemoryLowerBound_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.firstHaltMemoryLowerBound_of

/-- info: 'Minerva.Transition.Adapter.Hard.theoremN_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.theoremN_of

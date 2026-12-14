import Minerva.Transition.AdapterHard

set_option autoImplicit false

/-!
# Forced response for the hard family

 over the generic adapter model, continued from `Minerva.Transition.AdapterHard`. Every
adapter whose product admits the words of H answers a lane-one trigger at time `n` with the
configuration stream of the source at time `n`.

Definitions. `Rounds` is a stream of rounds: two observation streams and two guess
streams. `Rounds.script N` is the first `N` rounds, each followed by `ok`, and
`Rounds.monitor` and `Rounds.flag` are the run of D on the rounds and its violation flags.
`liveState` is the state of H after a word with no verdict. `memSeq` and `outSeq` are the
memory and the outputs of T on an observation stream, `triggerAt n` is the stream with one
trigger at time `n`, and `selfRounds T z₁ z₂` takes the outputs of T as its guesses. `aInv`
is the state of the successor check after each round of lane two. `Covers M inp T` says
that C x T admits every word that H admits.

Proofs. `hRun_live` is the closed form of `hRun` before a verdict. `admits_pass_iff`,
`admits_fail_iff`, `admits_ok_iff`, and `admits_data_iff` are the rules of H after such a
word: after a round with a violation H admits `pass` and `fail`, after a round without one
only `ok`, and a DATA letter only at a Live state. `hRun_script` and `hRun_script_pass`: H
admits a script with no violation, and then the round of the first violation and `pass`.
`laneRun_self_pass`: no lane of C x T admits a self-guessing script, the next round, and
`pass`, because the discrepancy flag of each lane stays `false`. `outSeq_triggerAt` reads
the response on a trigger stream, and `memOf_waiting` is the bridge from `memOf` to `memAt`
on waiting words. `aStep_first` and `aStep_succ` are the correctness of the successor check
over TM0 tapes. `flag_init` and `flag_adj` give the round flags of the initial and the
adjacent experiments. `covers_of_good` reads `Good` through Theorem V and `laneComplete`.
`forced_of_covers` proves forced response by induction on the time, with the first violation
of a self-guessing script as the distinguishing word. `forcedResponse`, `forcedResponseAll`,
and `firstHaltMemoryLowerBound` follow: a good adapter of a source that first halts at `t`
has at least `t + 1` memories. Some sources attain this bound and some do not; see
`Minerva.Transition.AdapterHardExamples`. `theoremN_of_witness` derives `TheoremN` from
`HaltingWitnessAll`.

Stated, proof owed. The module states no new proposition. `Minerva.Transition.AdapterWitness`
proves `HaltingWitness`, `TheoremN`, and `HardInstanceShape`, and
`Minerva.Transition.AdapterSource` proves `SourceExists`.

Evaluations. The module carries none.
-/

namespace Minerva.Transition.Adapter.Hard

open Turing

/-! ## Rounds and scripts (no source, no adapter) -/

section Script

variable {Q : Type}

/-- A stream of rounds: the two local observations and the two guesses of each round. -/
structure Rounds (Q : Type) where
  z₁ : ℕ → Bool
  z₂ : ℕ → Bool
  b₁ : ℕ → Out Q
  b₂ : ℕ → Out Q

/-- The DATA letter of round `i`. -/
def Rounds.letter (ρ : Rounds Q) (i : ℕ) : Lt Q := .data (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)

/-- The first `N` rounds, each followed by `ok`. -/
def Rounds.script (ρ : Rounds Q) : ℕ → List (Lt Q)
  | 0 => []
  | N + 1 => ρ.script N ++ [ρ.letter N, .ok]

/-- A script has no verdict letter. -/
theorem Rounds.script_live (ρ : Rounds Q) (N : ℕ) :
    ∀ l ∈ ρ.script N ++ [ρ.letter N], l ≠ .pass ∧ l ≠ .fail := by
  induction N with
  | zero => simp [Rounds.script, Rounds.letter]
  | succ N ih =>
    intro l hl
    simp only [Rounds.script, List.append_assoc, List.cons_append, List.nil_append,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl | hl | hl
    · exact ih l (List.mem_append_left _ hl)
    · subst hl; simp [Rounds.letter]
    · subst hl; simp
    · subst hl; simp [Rounds.letter]

end Script

/-! ## The run of H -/

section H

variable {Q : Type} [DecidableEq Q] [Inhabited Q]

/-- `hRun` on an append: the run on the prefix, then the fold of `hNext`. -/
theorem hRun_append (M : TM0.Machine Bool Q) (inp : List Bool) (w v : List (Lt Q)) :
    hRun M inp (w ++ v) = (hRun M inp w).bind fun s => v.foldlM (hNext M inp) s := by
  simp only [hRun, List.foldlM_append]
  rfl

/-- `hRun` on `w ++ [a]` is the run on `w`, then one row of H. -/
theorem hRun_concat (M : TM0.Machine Bool Q) (inp : List Bool) (w : List (Lt Q)) (a : Lt Q) :
    hRun M inp (w ++ [a]) = (hRun M inp w).bind (hNext M inp · a) := by
  rw [hRun_append]
  cases hRun M inp w <;> simp

/-- The state of H after a word with no verdict: after a DATA letter, the pending
publication with the state and the flag of D; on the empty word and after `ok`, the Live
state with the state of D. -/
def liveState (M : TM0.Machine Bool Q) (inp : List Bool) (w : List (Lt Q)) : HSt Q :=
  if w.getLast?.any Lt.isData then .pub (monitorOf M inp w).1 (monitorOf M inp w).2
  else .await (monitorOf M inp w).1

/-- The closed form of `hRun` before a verdict: a run of H on a word with no `pass` and no
`fail` ends at `liveState`. -/
theorem hRun_live {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)} {s : HSt Q}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) (h : hRun M inp w = some s) :
    s = liveState M inp w := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    obtain rfl : HSt.await DSt.init = s := Option.some.inj h
    simp [liveState, monitorOf]
  | append_singleton w a ih =>
    have hw' : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail := fun l hl => hw l (List.mem_append_left _ hl)
    have ha := hw a (by simp)
    rw [hRun_concat] at h
    rcases h₀ : hRun M inp w with _ | s₀
    · simp [h₀] at h
    simp only [h₀, Option.bind_some] at h
    have hs₀ := ih hw' h₀
    subst hs₀
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      unfold liveState at h ⊢
      split at h
      · simp [hNext] at h
      · simp only [hNext, Option.some.injEq] at h
        subst h
        simp [monitorOf_concat, monitorStep, Lt.isData]
    | ok =>
      unfold liveState at h ⊢
      split at h
      · rcases hb : (monitorOf M inp w).2
        · simp only [hb, hNext, Option.some.injEq] at h
          subst h
          simp [monitorOf_concat, monitorStep, Lt.isData]
        · simp [hb, hNext] at h
      · simp [hNext] at h
    | pass => exact absurd rfl ha.1
    | fail => exact absurd rfl ha.2

/-- One letter after a live word: a row of H from `liveState`. -/
theorem hRun_snoc_live {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) (h : (hRun M inp w).isSome = true) (a : Lt Q) :
    hRun M inp (w ++ [a]) = hNext M inp (liveState M inp w) a := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  rw [hRun_concat, hs, Option.bind_some, hRun_live hw hs]

/-- A prefix of an admitted word is admitted. -/
theorem hRun_isSome_of_concat {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    {a : Lt Q} (h : (hRun M inp (w ++ [a])).isSome = true) : (hRun M inp w).isSome = true := by
  rw [hRun_concat] at h
  cases h₀ : hRun M inp w <;> simp_all

/-- The rule of H at `pass` after a live word: H admits `pass` exactly after a DATA letter
whose round of D finds a violation. -/
theorem admits_pass_iff {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) :
    (hRun M inp (w ++ [.pass])).isSome = true ↔
      (hRun M inp w).isSome = true ∧ w.getLast?.any Lt.isData = true ∧
        (monitorOf M inp w).2 = true := by
  constructor
  · intro h
    have h₀ := hRun_isSome_of_concat h
    rw [hRun_snoc_live hw h₀] at h
    unfold liveState at h
    split at h
    · rcases hb : (monitorOf M inp w).2
      · simp [hb, hNext] at h
      · exact ⟨h₀, by assumption, rfl⟩
    · simp [hNext] at h
  · rintro ⟨h₀, hd, hb⟩
    rw [hRun_snoc_live hw h₀]
    simp [liveState, hd, hb, hNext]

/-- The rule of H at `fail` after a live word: the same as at `pass`. -/
theorem admits_fail_iff {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) :
    (hRun M inp (w ++ [.fail])).isSome = true ↔
      (hRun M inp w).isSome = true ∧ w.getLast?.any Lt.isData = true ∧
        (monitorOf M inp w).2 = true := by
  constructor
  · intro h
    have h₀ := hRun_isSome_of_concat h
    rw [hRun_snoc_live hw h₀] at h
    unfold liveState at h
    split at h
    · rcases hb : (monitorOf M inp w).2
      · simp [hb, hNext] at h
      · exact ⟨h₀, by assumption, rfl⟩
    · simp [hNext] at h
  · rintro ⟨h₀, hd, hb⟩
    rw [hRun_snoc_live hw h₀]
    simp [liveState, hd, hb, hNext]

/-- The rule of H at `ok` after a live word: H admits `ok` exactly after a DATA letter
whose round of D finds no violation. -/
theorem admits_ok_iff {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) :
    (hRun M inp (w ++ [.ok])).isSome = true ↔
      (hRun M inp w).isSome = true ∧ w.getLast?.any Lt.isData = true ∧
        (monitorOf M inp w).2 = false := by
  constructor
  · intro h
    have h₀ := hRun_isSome_of_concat h
    rw [hRun_snoc_live hw h₀] at h
    unfold liveState at h
    split at h
    · rcases hb : (monitorOf M inp w).2
      · exact ⟨h₀, by assumption, rfl⟩
      · simp [hb, hNext] at h
    · simp [hNext] at h
  · rintro ⟨h₀, hd, hb⟩
    rw [hRun_snoc_live hw h₀]
    simp [liveState, hd, hb, hNext]

/-- The rule of H at a DATA letter after a live word: H admits it exactly at a Live state,
that is, on the empty word or after `ok`. -/
theorem admits_data_iff {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    (hw : ∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) (a₁ a₂ : Bool) (b₁ b₂ : Out Q) :
    (hRun M inp (w ++ [.data a₁ a₂ b₁ b₂])).isSome = true ↔
      (hRun M inp w).isSome = true ∧ w.getLast?.any Lt.isData = false := by
  constructor
  · intro h
    have h₀ := hRun_isSome_of_concat h
    rw [hRun_snoc_live hw h₀] at h
    unfold liveState at h
    split at h
    · simp [hNext] at h
    · exact ⟨h₀, Bool.eq_false_iff.mpr ‹_›⟩
  · rintro ⟨h₀, hd⟩
    rw [hRun_snoc_live hw h₀]
    simp [liveState, hd, hNext]

/-- The run of D on rounds: its state before round `i`. -/
def Rounds.monitor (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) : ℕ → DSt Q
  | 0 => DSt.init
  | i + 1 => (dStep M inp (ρ.monitor M inp i) (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).1

/-- The violation flag of D in round `i`. -/
def Rounds.flag (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) (i : ℕ) : Bool :=
  (dStep M inp (ρ.monitor M inp i) (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).2

/-- The state of D after a script is the run of D on its rounds. -/
theorem monitorOf_script (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) (N : ℕ) :
    (monitorOf M inp (ρ.script N)).1 = ρ.monitor M inp N ∧
      monitorOf M inp (ρ.script N ++ [ρ.letter N]) = (ρ.monitor M inp (N + 1), ρ.flag M inp N) := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    have e : ρ.script (N + 1) = (ρ.script N ++ [ρ.letter N]) ++ [.ok] := by
      simp [Rounds.script]
    have h1 : (monitorOf M inp (ρ.script (N + 1))).1 = ρ.monitor M inp (N + 1) := by
      rw [e, monitorOf_concat, ih.2]
      rfl
    refine ⟨h1, ?_⟩
    rw [monitorOf_concat, Prod.ext_iff]
    simp only [monitorStep, Rounds.letter]
    rw [h1]
    exact ⟨rfl, rfl⟩

/-- H admits every script whose rounds find no violation; it ends at the Live state. -/
theorem hRun_script {M : TM0.Machine Bool Q} {inp : List Bool} {ρ : Rounds Q} {N : ℕ}
    (h : ∀ i < N, ρ.flag M inp i = false) :
    hRun M inp (ρ.script N) = some (.await (ρ.monitor M inp N)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have e : ρ.script (N + 1) = ρ.script N ++ [ρ.letter N, .ok] := rfl
    rw [e, hRun_append, ih (fun i hi => h i (by omega)), Option.bind_some]
    have hN := h N (by omega)
    simp only [List.foldlM_cons, List.foldlM_nil, Rounds.letter, hNext]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hf : (dStep M inp (ρ.monitor M inp N) (ρ.z₁ N) (ρ.z₂ N) (ρ.b₁ N) (ρ.b₂ N)).2 = false := hN
    rw [hf]
    rfl

/-- H admits a script, the next round, and `pass` when the next round is the first round
with a violation. -/
theorem hRun_script_pass {M : TM0.Machine Bool Q} {inp : List Bool} {ρ : Rounds Q} {N : ℕ}
    (h : ∀ i < N, ρ.flag M inp i = false) (hN : ρ.flag M inp N = true) :
    hRun M inp (ρ.script N ++ [ρ.letter N, .pass]) = some .modeP := by
  rw [hRun_append, hRun_script h, Option.bind_some]
  simp only [List.foldlM_cons, List.foldlM_nil, Rounds.letter, hNext]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hf : (dStep M inp (ρ.monitor M inp N) (ρ.z₁ N) (ρ.z₂ N) (ρ.b₁ N) (ρ.b₂ N)).2 = true := hN
  rw [hf]
  rfl

end H

/-! ## The memory of T on observation streams, and the lanes -/

section Lanes

variable {Q : Type} {Mem : Type}

/-- The memory of T after the first `i` values of an observation stream. -/
def memSeq (T : Adapter Q Mem) (z : ℕ → Bool) : ℕ → Mem
  | 0 => T.init ()
  | i + 1 => (T.choose (memSeq T z i) () (z i)).2

/-- The output of T in round `i` of an observation stream. -/
def outSeq (T : Adapter Q Mem) (z : ℕ → Bool) (i : ℕ) : Out Q :=
  (T.choose (memSeq T z i) () (z i)).1

/-- The private-value stream of lane `j`. -/
def Lane.zs (j : Lane) (z₁ z₂ : ℕ → Bool) : ℕ → Bool := fun i => j.z (z₁ i) (z₂ i)

/-- The self-guessing rounds of T: the guesses are the outputs of T on the two streams. -/
def selfRounds (T : Adapter Q Mem) (z₁ z₂ : ℕ → Bool) : Rounds Q :=
  ⟨z₁, z₂, outSeq T z₁, outSeq T z₂⟩

/-- The guess of each lane in a self-guessing round is the output of T on the lane. -/
theorem Lane.guess_outSeq (T : Adapter Q Mem) (j : Lane) (z₁ z₂ : ℕ → Bool) (i : ℕ) :
    j.guess (outSeq T z₁ i) (outSeq T z₂ i) = outSeq T (j.zs z₁ z₂) i := by
  cases j <;> rfl

/-- The trigger stream at time `n`. -/
def triggerAt (n i : ℕ) : Bool := decide (i = n)

/-- Before the trigger, the memory on the trigger stream is `memAt`. -/
theorem memSeq_triggerAt (T : Adapter Q Mem) {n i : ℕ} (hi : i ≤ n) :
    memSeq T (triggerAt n) i = memAt T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hz : triggerAt n i = false := by simp only [triggerAt, decide_eq_false_iff_not]; omega
    rw [memSeq, ih (by omega), hz]
    show waitStep T (memAt T i) = memAt T (i + 1)
    simp only [memAt, Function.iterate_succ_apply']

/-- After the trigger, the memory on the trigger stream follows waiting observations. -/
theorem memSeq_triggerAt_after (T : Adapter Q Mem) (n k : ℕ) :
    memSeq T (triggerAt n) (n + 1 + k) = (waitStep T)^[k] (T.choose (memAt T n) () true).2 := by
  induction k with
  | zero =>
    rw [Nat.add_zero, memSeq, memSeq_triggerAt T le_rfl]
    simp [triggerAt]
  | succ k ih =>
    have hz : triggerAt n (n + 1 + k) = false := by
      simp only [triggerAt, decide_eq_false_iff_not]; omega
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, memSeq, ih, hz,
      Function.iterate_succ_apply']
    rfl

/-- The outputs on the trigger stream from the trigger on are the response. -/
theorem outSeq_triggerAt (T : Adapter Q Mem) (n k : ℕ) :
    outSeq T (triggerAt n) (n + k) = response T n k := by
  cases k with
  | zero =>
    simp [outSeq, memSeq_triggerAt T le_rfl, triggerAt, response, respondFrom]
  | succ k =>
    have hz : triggerAt n (n + 1 + k) = false := by
      simp only [triggerAt, decide_eq_false_iff_not]; omega
    rw [show n + (k + 1) = n + 1 + k by omega, outSeq, memSeq_triggerAt_after, hz]
    rfl

/-- The bridge from `memOf` to `memAt`: on a word whose private values on lane `j` are all
waiting observations, the memory of T is the memory at a trigger after that many rounds. -/
theorem memOf_waiting (T : Adapter Q Mem) (j : Lane)
    (w : List (Lt Q)) (h : ∀ z ∈ j.values w, z = false) :
    memOf T j w = memAt T (j.values w).length := by
  unfold memOf memAt
  generalize j.values w = vs at h ⊢
  suffices ∀ m, vs.foldl (fun m z => (T.choose m () z).2) m = (waitStep T)^[vs.length] m from
    this _
  induction vs with
  | nil => intro m; rfl
  | cons z vs ih =>
    intro m
    have hz := h z (by simp)
    subst hz
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    exact ih (fun z hz => h z (by simp [hz])) _

variable [DecidableEq Q] [Inhabited Q]

omit [Inhabited Q] in
/-- An `ok` keeps the memory of a lane. -/
theorem memOf_ok (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) :
    memOf T j (w ++ [.ok]) = memOf T j w := by
  rw [memOf_concat]
  rfl

omit [Inhabited Q] in
/-- An `ok` keeps the discrepancy flag of a lane. -/
theorem flagOf_ok (T : Adapter Q Mem) (j : Lane) (w : List (Lt Q)) :
    flagOf T j (w ++ [.ok]) = flagOf T j w := by
  rw [flagOf_concat]
  rfl

omit [Inhabited Q] in
/-- A self-guessing round extends the lane invariant of a script: the memory follows the
private-value stream of the lane, and the flag stays `false`. -/
theorem memOf_self_letter (T : Adapter Q Mem) (j : Lane) (z₁ z₂ : ℕ → Bool) (N : ℕ)
    (w : List (Lt Q)) (hm : memOf T j w = memSeq T (j.zs z₁ z₂) N) (hf : flagOf T j w = false) :
    memOf T j (w ++ [(selfRounds T z₁ z₂).letter N]) = memSeq T (j.zs z₁ z₂) (N + 1) ∧
      flagOf T j (w ++ [(selfRounds T z₁ z₂).letter N]) = false := by
  rw [memOf_concat, flagOf_concat, hm, hf]
  simp only [flagStep, Rounds.letter, selfRounds, Lane.guess_outSeq]
  refine ⟨rfl, ?_⟩
  simp [outSeq, Lane.zs]

omit [Inhabited Q] in
/-- On a self-guessing script, the memory of lane `j` is the memory on its private-value
stream, and the discrepancy flag of every lane stays `false`. -/
theorem memOf_self (T : Adapter Q Mem) (j : Lane) (z₁ z₂ : ℕ → Bool) (N : ℕ) :
    memOf T j ((selfRounds T z₁ z₂).script N) = memSeq T (j.zs z₁ z₂) N ∧
      flagOf T j ((selfRounds T z₁ z₂).script N) = false := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    obtain ⟨hm, hf⟩ := memOf_self_letter T j z₁ z₂ N _ ih.1 ih.2
    have e : (selfRounds T z₁ z₂).script (N + 1) =
        ((selfRounds T z₁ z₂).script N ++ [(selfRounds T z₁ z₂).letter N]) ++ [.ok] := by
      simp [Rounds.script]
    rw [e, memOf_ok, flagOf_ok]
    exact ⟨hm, hf⟩

/-- No lane of C x T admits a self-guessing script, the next round, and `pass`: the
discrepancy flag of every lane is `false`, so its verdict is `fail`. -/
theorem laneRun_self_pass (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem)
    (j : Lane) (z₁ z₂ : ℕ → Bool) (N : ℕ) :
    laneRun M inp T j ((selfRounds T z₁ z₂).script N ++ [(selfRounds T z₁ z₂).letter N, .pass]) =
      none := by
  rcases h : laneRun M inp T j
      ((selfRounds T z₁ z₂).script N ++ [(selfRounds T z₁ z₂).letter N, .pass]) with _ | ⟨c, m⟩
  · rfl
  · exfalso
    have h' : laneRun M inp T j (((selfRounds T z₁ z₂).script N ++
        [(selfRounds T z₁ z₂).letter N]) ++ .pass :: []) = some (c, m) := by
      simpa using h
    obtain ⟨-, -, hv, -⟩ := laneRun_tail ((selfRounds T z₁ z₂).script_live N) (Or.inl rfl) h'
    rw [(memOf_self_letter T j z₁ z₂ N _ (memOf_self T j z₁ z₂ N).1
      (memOf_self T j z₁ z₂ N).2).2] at hv
    cases j <;> simp [Lane.verdict] at hv

end Lanes

/-! ## The monitor over TM0 tapes -/

section Monitor

variable {Q : Type} [DecidableEq Q] [Inhabited Q]

omit [DecidableEq Q] in
/-- The initial stream is blank beyond the input. -/
theorem enc_init_of_le {inp : List Bool} {k : ℕ} (hk : inp.length ≤ k + 1) :
    enc (TM0.init inp : TM0.Cfg Bool Q) (k + 1) = .pair false false := by
  simp only [enc, TM0.init, Tape.mk₁, Tape.mk₂, Tape.mk'_left, Tape.mk'_right,
    ListBlank.tail_mk, ListBlank.nth_mk, Out.pair.injEq]
  exact ⟨List.getI_eq_default _ (by simp), List.getI_eq_default _ (by simp; omega)⟩

omit [DecidableEq Q] in
/-- The saturated position of the initial check reads the same symbol of the initial
stream. -/
theorem enc_init_min (inp : List Bool) (k : ℕ) :
    enc (TM0.init inp : TM0.Cfg Bool Q) (min k (inp.length + 1)) = enc (TM0.init inp) k := by
  rcases le_or_gt k (inp.length + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [enc_init_of_le (by omega), enc_init_of_le (by omega)]

/-- One waiting round of the initial check at a saturated position. -/
theorem iStep_pos (inp : List Bool) (k : ℕ) (b : Out Q) :
    iStep (TM0.init inp) (inp.length + 1) (.pos (min (k + 1) (inp.length + 1))) false b =
      (.pos (min (k + 2) (inp.length + 1)), b != enc (TM0.init inp) (k + 1)) := by
  simp only [iStep, enc_init_min]
  congr 2
  omega

/-- The state of the successor check after the round of lane two at distance `k`, when
lane one carries the stream of `c`: the copy buffer for a halt or a write; the head and the
left symbol, then two left symbols, for a right move; the head and the right symbol, then
two right symbols, for a left move. -/
def aInv (M : TM0.Machine Bool Q) (c : TM0.Cfg Bool Q) (k : ℕ) : ASt Q :=
  match M c.q c.Tape.head with
  | none => .copy (enc c (k + 1))
  | some (_, .write _) => .copy (enc c (k + 1))
  | some (_, .move .right) =>
    match k with
    | 0 => .r1 c.Tape.head (c.Tape.left.nth 0)
    | k + 1 => .r (c.Tape.left.nth k) (c.Tape.left.nth (k + 1))
  | some (_, .move .left) =>
    match k with
    | 0 => .l1 c.Tape.head (c.Tape.right.nth 0)
    | k + 1 => .l (c.Tape.right.nth k) (c.Tape.right.nth (k + 1))

/-- The first round of lane two: with the header of `c` buffered and the first pair of `c`
on lane one, the successor check flags exactly a guess that differs from the header of
`next M c`. -/
theorem aStep_first (M : TM0.Machine Bool Q) (c : TM0.Cfg Bool Q) (b : Out Q) :
    aStep M (.wait (enc c 0)) false true (enc c 1) b = (aInv M c 0, b != enc (next M c) 0) := by
  obtain ⟨q, ⟨h, L, R⟩⟩ := c
  rcases hM : M q h with _ | ⟨q', d | s'⟩
  · simp [aStep, aInv, enc, next, TM0.step, hM]
  · cases d <;> simp [aStep, aInv, enc, next, TM0.step, hM, Tape.move]
  · simp [aStep, aInv, enc, next, TM0.step, hM, Tape.write]

/-- A later round of lane two: with symbol `k + 2` of `c` on lane one, the successor check
flags exactly a guess that differs from symbol `k + 1` of `next M c`. -/
theorem aStep_succ (M : TM0.Machine Bool Q) (c : TM0.Cfg Bool Q) (k : ℕ) (b : Out Q) :
    aStep M (aInv M c k) false false (enc c (k + 2)) b =
      (aInv M c (k + 1), b != enc (next M c) (k + 1)) := by
  obtain ⟨q, ⟨h, L, R⟩⟩ := c
  rcases hM : M q h with _ | ⟨q', d | s'⟩
  · simp [aStep, aInv, enc, next, TM0.step, hM]
  · cases d <;> cases k <;> simp [aStep, aInv, enc, next, TM0.step, hM, Tape.move]
  · simp [aStep, aInv, enc, next, TM0.step, hM, Tape.write]

omit [DecidableEq Q] in
/-- The successor step of the configuration stream. -/
theorem run_succ (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) :
    run M inp (n + 1) = next M (run M inp n) :=
  Function.iterate_succ_apply' _ _ _

/-- The flag of a round is the disjunction of the flags of the three checks. -/
theorem Rounds.flag_eq (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) (i : ℕ) :
    ρ.flag M inp i =
      ((iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp i).i (ρ.z₁ i) (ρ.b₁ i)).2 ||
        (eStep (ρ.monitor M inp i).e (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).2 ||
        (aStep M (ρ.monitor M inp i).a (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).2) := rfl

/-- The initial check when lane one triggers at round 0: it reads the initial stream. -/
theorem iRun_init (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q)
    (hz : ρ.z₁ = triggerAt 0) (k : ℕ) :
    (ρ.monitor M inp (k + 1)).i = .pos (min (k + 1) (inp.length + 1)) ∧
      (iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp k).i (ρ.z₁ k) (ρ.b₁ k)).2 =
        (ρ.b₁ k != enc (TM0.init inp) k) := by
  induction k with
  | zero =>
    simp [Rounds.monitor, dStep, iStep, hz, triggerAt, DSt.init]
  | succ k ih =>
    have hzk : ρ.z₁ (k + 1) = false := by simp [hz, triggerAt]
    have hk : (ρ.monitor M inp (k + 1 + 1)).i =
        (iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp (k + 1)).i (ρ.z₁ (k + 1))
          (ρ.b₁ (k + 1))).1 := rfl
    rw [hk, ih.1, hzk, iStep_pos]
    exact ⟨rfl, rfl⟩

/-- The initial check when lane one does not trigger at round 0: it is off. -/
theorem iRun_off (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q)
    (hz : ρ.z₁ 0 = false) (k : ℕ) :
    (ρ.monitor M inp (k + 1)).i = .off ∧
      (iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp k).i (ρ.z₁ k) (ρ.b₁ k)).2 =
        false := by
  induction k with
  | zero => simp [Rounds.monitor, dStep, iStep, hz, DSt.init]
  | succ k ih =>
    have hk : (ρ.monitor M inp (k + 1 + 1)).i =
        (iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp (k + 1)).i (ρ.z₁ (k + 1))
          (ρ.b₁ (k + 1))).1 := rfl
    rw [hk, ih.1]
    exact ⟨rfl, rfl⟩

omit [Inhabited Q] in
/-- One round of the equal check at `pre` or `off` when the two lanes do not both
trigger: it stays at `pre` or `off` and does not flag. -/
theorem eStep_quiet (e : ESt) (he : e = .pre ∨ e = .off) (a₁ a₂ : Bool)
    (ha : (a₁ && a₂) = false) (b₁ b₂ : Out Q) :
    ((eStep e a₁ a₂ b₁ b₂).1 = .pre ∨ (eStep e a₁ a₂ b₁ b₂).1 = .off) ∧
      (eStep e a₁ a₂ b₁ b₂).2 = false := by
  rcases he with rfl | rfl <;> cases a₁ <;> cases a₂ <;> simp_all [eStep]

/-- The equal check when the two lanes never trigger in one round: it never flags. -/
theorem eRun_off (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q)
    (hz : ∀ i, (ρ.z₁ i && ρ.z₂ i) = false) (k : ℕ) :
    ((ρ.monitor M inp k).e = .pre ∨ (ρ.monitor M inp k).e = .off) ∧
      (eStep (ρ.monitor M inp k).e (ρ.z₁ k) (ρ.z₂ k) (ρ.b₁ k) (ρ.b₂ k)).2 = false := by
  have inv : ∀ k, (ρ.monitor M inp k).e = .pre ∨ (ρ.monitor M inp k).e = .off := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih => exact (eStep_quiet _ ih _ _ (hz k) _ _).1
  exact ⟨inv k, (eStep_quiet _ (inv k) _ _ (hz k) _ _).2⟩

/-- One round of the successor check at `pre`, at a buffered header, or at `off`, when lane
two waits: it stays among these states and does not flag. -/
theorem aStep_quiet (M : TM0.Machine Bool Q) (s : ASt Q)
    (hs : s = .pre ∨ (∃ x, s = .wait x) ∨ s = .off) (a₁ : Bool) (b₁ b₂ : Out Q) :
    ((aStep M s a₁ false b₁ b₂).1 = .pre ∨ (∃ x, (aStep M s a₁ false b₁ b₂).1 = .wait x) ∨
        (aStep M s a₁ false b₁ b₂).1 = .off) ∧ (aStep M s a₁ false b₁ b₂).2 = false := by
  rcases hs with rfl | ⟨x, rfl⟩ | rfl
  · cases a₁ <;> simp [aStep]
  · cases x <;> cases a₁ <;> simp [aStep]
  · cases a₁ <;> simp [aStep]

/-- The successor check when lane two never triggers: it never flags. -/
theorem aRun_quiet (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q)
    (hz : ∀ i, ρ.z₂ i = false) (k : ℕ) :
    (aStep M (ρ.monitor M inp k).a (ρ.z₁ k) (ρ.z₂ k) (ρ.b₁ k) (ρ.b₂ k)).2 = false := by
  have inv : ∀ k, (ρ.monitor M inp k).a = .pre ∨ (∃ x, (ρ.monitor M inp k).a = .wait x) ∨
      (ρ.monitor M inp k).a = .off := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      show (aStep M (ρ.monitor M inp k).a (ρ.z₁ k) (ρ.z₂ k) (ρ.b₁ k) (ρ.b₂ k)).1 = .pre ∨
        (∃ x, (aStep M (ρ.monitor M inp k).a (ρ.z₁ k) (ρ.z₂ k) (ρ.b₁ k) (ρ.b₂ k)).1 = .wait x) ∨
        (aStep M (ρ.monitor M inp k).a (ρ.z₁ k) (ρ.z₂ k) (ρ.b₁ k) (ρ.b₂ k)).1 = .off
      rw [hz k]
      exact (aStep_quiet M _ ih (ρ.z₁ k) (ρ.b₁ k) (ρ.b₂ k)).1
  rw [hz k]
  exact (aStep_quiet M _ (inv k) (ρ.z₁ k) (ρ.b₁ k) (ρ.b₂ k)).2

/-- The successor check on adjacent triggers: lane one triggers at `n` with the stream of
`c`, and lane two triggers at `n + 1`. Before round `n + 1` it does not flag; in round
`n + 1 + k` it flags exactly a guess on lane two that differs from symbol `k` of
`next M c`. -/
theorem aRun_adj (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) (n : ℕ)
    (c : TM0.Cfg Bool Q) (hz₁ : ρ.z₁ = triggerAt n) (hz₂ : ρ.z₂ = triggerAt (n + 1))
    (hb : ∀ k, ρ.b₁ (n + k) = enc c k) (i : ℕ) :
    (aStep M (ρ.monitor M inp i).a (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).2 =
      (decide (n + 1 ≤ i) && (ρ.b₂ i != enc (next M c) (i - (n + 1)))) := by
  have hpre : ∀ i ≤ n, (ρ.monitor M inp i).a = .pre := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have h₁ : ρ.z₁ i = false := by rw [hz₁]; simp only [triggerAt, decide_eq_false_iff_not]; omega
      have h₂ : ρ.z₂ i = false := by rw [hz₂]; simp only [triggerAt, decide_eq_false_iff_not]; omega
      show (aStep M (ρ.monitor M inp i).a (ρ.z₁ i) (ρ.z₂ i) (ρ.b₁ i) (ρ.b₂ i)).1 = .pre
      rw [ih (by omega), h₁, h₂]
      rfl
  have hn₁ : ρ.z₁ n = true := by simp [hz₁, triggerAt]
  have hn₂ : ρ.z₂ n = false := by simp [hz₂, triggerAt]
  have hwait : (ρ.monitor M inp (n + 1)).a = .wait (enc c 0) := by
    show (aStep M (ρ.monitor M inp n).a (ρ.z₁ n) (ρ.z₂ n) (ρ.b₁ n) (ρ.b₂ n)).1 = _
    rw [hpre n le_rfl, hn₁, hn₂, ← hb 0, Nat.add_zero]
    rfl
  have hm₁ : ρ.z₁ (n + 1) = false := by
    simp only [hz₁, triggerAt, decide_eq_false_iff_not]; omega
  have hm₂ : ρ.z₂ (n + 1) = true := by simp [hz₂, triggerAt]
  have hk₁ : ∀ k, ρ.z₁ (n + 2 + k) = false := fun k => by
    simp only [hz₁, triggerAt, decide_eq_false_iff_not]; omega
  have hk₂ : ∀ k, ρ.z₂ (n + 2 + k) = false := fun k => by
    simp only [hz₂, triggerAt, decide_eq_false_iff_not]; omega
  have hb₁ : ρ.b₁ (n + 1) = enc c 1 := hb 1
  have hb₂ : ∀ k, ρ.b₁ (n + 2 + k) = enc c (k + 2) := fun k => by
    rw [show n + 2 + k = n + (k + 2) by omega]; exact hb _
  have hinv : ∀ k, (ρ.monitor M inp (n + 2 + k)).a = aInv M c k := by
    intro k
    induction k with
    | zero =>
      show (aStep M (ρ.monitor M inp (n + 1)).a (ρ.z₁ (n + 1)) (ρ.z₂ (n + 1)) (ρ.b₁ (n + 1))
        (ρ.b₂ (n + 1))).1 = _
      rw [hwait, hm₁, hm₂, hb₁, aStep_first]
    | succ k ih =>
      show (aStep M (ρ.monitor M inp (n + 2 + k)).a (ρ.z₁ (n + 2 + k)) (ρ.z₂ (n + 2 + k))
        (ρ.b₁ (n + 2 + k)) (ρ.b₂ (n + 2 + k))).1 = _
      rw [ih, hk₁, hk₂, hb₂, aStep_succ]
  rcases lt_trichotomy i n with hi | rfl | hi
  · have h₁ : ρ.z₁ i = false := by rw [hz₁]; simp only [triggerAt, decide_eq_false_iff_not]; omega
    have h₂ : ρ.z₂ i = false := by rw [hz₂]; simp only [triggerAt, decide_eq_false_iff_not]; omega
    have hd : decide (n + 1 ≤ i) = false := by simp only [decide_eq_false_iff_not]; omega
    rw [hpre i hi.le, h₁, h₂, hd, Bool.false_and]
    rfl
  · have hd : decide (i + 1 ≤ i) = false := by simp
    rw [hpre i le_rfl, hn₁, hn₂, hd, Bool.false_and]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + 1 + k := ⟨i - (n + 1), by omega⟩
    have hd : decide (n + 1 ≤ n + 1 + k) = true := by simp
    rw [hd, Bool.true_and, Nat.add_sub_cancel_left]
    cases k with
    | zero =>
      rw [Nat.add_zero, hwait, hm₁, hm₂, hb₁, aStep_first]
    | succ k =>
      rw [show n + 1 + (k + 1) = n + 2 + k by omega, hinv, hk₁, hk₂, hb₂, aStep_succ]

/-- The round flags of the initial experiment: lane one triggers at round 0 and lane two
waits. The flag of round `i` is a guess on lane one that differs from symbol `i` of the
initial stream. -/
theorem flag_init (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q)
    (hz₁ : ρ.z₁ = triggerAt 0) (hz₂ : ρ.z₂ = fun _ => false) (i : ℕ) :
    ρ.flag M inp i = (ρ.b₁ i != enc (TM0.init inp) i) := by
  rw [Rounds.flag_eq, (iRun_init M inp ρ hz₁ i).2,
    (eRun_off M inp ρ (fun i => by simp [hz₂]) i).2, aRun_quiet M inp ρ (by simp [hz₂]) i]
  simp

/-- The round flags of the adjacent experiment: lane one triggers at `n` with the stream of
`c`, lane two at `n + 1`, and `c` is the initial configuration when `n = 0`. -/
theorem flag_adj (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) (n : ℕ)
    (c : TM0.Cfg Bool Q) (hz₁ : ρ.z₁ = triggerAt n) (hz₂ : ρ.z₂ = triggerAt (n + 1))
    (hb : ∀ k, ρ.b₁ (n + k) = enc c k) (hc : n = 0 → c = TM0.init inp) (i : ℕ) :
    ρ.flag M inp i = (decide (n + 1 ≤ i) && (ρ.b₂ i != enc (next M c) (i - (n + 1)))) := by
  have hi : (iStep (TM0.init inp) (inp.length + 1) (ρ.monitor M inp i).i (ρ.z₁ i) (ρ.b₁ i)).2 =
      false := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(iRun_init M inp ρ hz₁ i).2, ← hc rfl, ← hb i, Nat.zero_add]
      simp
    · exact (iRun_off M inp ρ (by simp [hz₁, triggerAt]; omega) i).2
  have he := (eRun_off M inp ρ (fun i => by simp [hz₁, hz₂, triggerAt]; omega) i).2
  rw [Rounds.flag_eq, hi, he, aRun_adj M inp ρ n c hz₁ hz₂ hb i]
  simp

end Monitor

/-! ## The forcing induction -/

section Forcing

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- C x T admits every word that H admits from the anchor, read through `hRun` and the lane
runs. The forcing uses only this inclusion of open languages. -/
def Covers (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) : Prop :=
  ∀ w, (hRun M inp w).isSome = true → ∃ j, (laneRun M inp T j w).isSome = true

/-- A good adapter covers H: `Good` gives equal open languages at the anchor (Theorem V,
through `Instance.good_iff`), and `laneComplete` reads them through the run functions. -/
theorem covers_of_good {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hT : (hardOf M inp).Good T) : Covers M inp T := by
  haveI : Nonempty (Lt Q) := ⟨.ok⟩
  intro w hw
  have h := ((Instance.good_iff.mp hT).2.2 anchor rfl).1 w
  exact open_product_iff.mp (h.mp (open_canonical_iff.mpr hw))

/-- Under a covering adapter, a self-guessing script has no first violation: if no round
before `N` finds a violation, round `N` finds none. Otherwise the script, round `N`, and
`pass` form a word that H admits and no lane admits. -/
theorem flag_false_of_covers {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) (z₁ z₂ : ℕ → Bool) (N : ℕ)
    (h : ∀ i < N, (selfRounds T z₁ z₂).flag M inp i = false) :
    (selfRounds T z₁ z₂).flag M inp N = false := by
  by_contra hN
  rw [Bool.not_eq_false] at hN
  have hH := hRun_script_pass h hN
  obtain ⟨j, hj⟩ := hC _ (by rw [hH]; rfl)
  rw [laneRun_self_pass] at hj
  exact absurd hj (by simp)

omit [Inhabited Q] in
/-- A flag stream that marks the differences of `f` and `g` from time `s` on, and that has
no first `true`, shows `f = g`. -/
theorem eq_of_flags {f g : ℕ → Out Q} {flag : ℕ → Bool} (s : ℕ)
    (hflag : ∀ i, flag i = (decide (s ≤ i) && (f (i - s) != g (i - s))))
    (hno : ∀ N, (∀ i < N, flag i = false) → flag N = false) : f = g := by
  by_contra hne
  have hex : ∃ k, f k ≠ g k := by
    by_contra h
    exact hne (funext fun k => not_not.mp fun hk => h ⟨k, hk⟩)
  have hk : f (Nat.find hex) ≠ g (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, f k = g k := fun k hk' => not_not.mp (Nat.find_min hex hk')
  have hN := hno (s + Nat.find hex) fun i hi => by
    rw [hflag]
    by_cases hs : s ≤ i
    · simp [hs, hmin (i - s) (by omega)]
    · simp [hs]
  rw [hflag] at hN
  simp [hk] at hN

/-- Forced response at time 0, by the initial check. -/
theorem forced_zero {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) : response T 0 = enc (run M inp 0) := by
  apply eq_of_flags (flag := (selfRounds T (triggerAt 0) fun _ => false).flag M inp) 0
  · intro i
    rw [flag_init M inp _ rfl rfl i]
    have := outSeq_triggerAt T 0 i
    rw [Nat.zero_add] at this
    simp only [selfRounds, this, Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and]
    rfl
  · exact fun N h => flag_false_of_covers hC _ _ N h

/-- Forced response at time `n + 1` from time `n`, by the successor check. -/
theorem forced_succ {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) (n : ℕ) (ih : response T n = enc (run M inp n)) :
    response T (n + 1) = enc (run M inp (n + 1)) := by
  apply eq_of_flags (flag := (selfRounds T (triggerAt n) (triggerAt (n + 1))).flag M inp) (n + 1)
  · intro i
    rw [flag_adj M inp _ n (run M inp n) rfl rfl
      (fun k => by simp only [selfRounds]; rw [outSeq_triggerAt, ih])
      (fun h => by subst h; rfl) i]
    by_cases h : n + 1 ≤ i
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [selfRounds, outSeq_triggerAt, run_succ, Nat.add_sub_cancel_left]
    · simp [h]
  · exact fun N h => flag_false_of_covers hC _ _ N h

/-- Forced response for every covering adapter over any memory type. -/
theorem forced_of_covers {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) : ∀ n, response T n = enc (run M inp n)
  | 0 => forced_zero hC
  | n + 1 => forced_succ hC n (forced_of_covers hC n)

/-- `ForcedResponse` for every source machine and input. -/
theorem forcedResponse (M : TM0.Machine Bool Q) (inp : List Bool) : ForcedResponse M inp :=
  fun _ _ hT => forced_of_covers (covers_of_good hT)

end Forcing

/-- Forced response for every machine and input: `ForcedResponseAll`. -/
theorem forcedResponseAll : ForcedResponseAll :=
  fun _ _ _ M inp => forcedResponse M inp

/-- The first-halt memory lower bound with `δ = 0`: a good adapter of a source that first
halts at `t` has at least `t + 1` memories. -/
theorem firstHaltMemoryLowerBound : FirstHaltMemoryLowerBound :=
  firstHaltMemoryLowerBound_of forcedResponseAll

/-- `TheoremN` from `HaltingWitnessAll` alone: `forcedResponseAll` proves the other premise
of `theoremN_of`. -/
theorem theoremN_of_witness (hW : HaltingWitnessAll) : TheoremN :=
  theoremN_of hW forcedResponseAll

end Minerva.Transition.Adapter.Hard

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.letter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.letter

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.script' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.script

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.script_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.script_live

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_append

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_concat

/-- info: 'Minerva.Transition.Adapter.Hard.liveState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.liveState

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_live

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_snoc_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_snoc_live

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_isSome_of_concat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_isSome_of_concat

/-- info: 'Minerva.Transition.Adapter.Hard.admits_pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.admits_pass_iff

/-- info: 'Minerva.Transition.Adapter.Hard.admits_fail_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.admits_fail_iff

/-- info: 'Minerva.Transition.Adapter.Hard.admits_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.admits_ok_iff

/-- info: 'Minerva.Transition.Adapter.Hard.admits_data_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.admits_data_iff

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.monitor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.monitor

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.flag

/-- info: 'Minerva.Transition.Adapter.Hard.monitorOf_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitorOf_script

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_script' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_script

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_script_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_script_pass

/-- info: 'Minerva.Transition.Adapter.Hard.memSeq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memSeq

/-- info: 'Minerva.Transition.Adapter.Hard.outSeq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.outSeq

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.zs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.zs

/-- info: 'Minerva.Transition.Adapter.Hard.selfRounds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.selfRounds

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.guess_outSeq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.guess_outSeq

/-- info: 'Minerva.Transition.Adapter.Hard.triggerAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.triggerAt

/-- info: 'Minerva.Transition.Adapter.Hard.memSeq_triggerAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memSeq_triggerAt

/-- info: 'Minerva.Transition.Adapter.Hard.memSeq_triggerAt_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memSeq_triggerAt_after

/-- info: 'Minerva.Transition.Adapter.Hard.outSeq_triggerAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.outSeq_triggerAt

/-- info: 'Minerva.Transition.Adapter.Hard.memOf_waiting' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf_waiting

/-- info: 'Minerva.Transition.Adapter.Hard.memOf_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf_ok

/-- info: 'Minerva.Transition.Adapter.Hard.flagOf_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flagOf_ok

/-- info: 'Minerva.Transition.Adapter.Hard.memOf_self_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf_self_letter

/-- info: 'Minerva.Transition.Adapter.Hard.memOf_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memOf_self

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_self_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_self_pass

/-- info: 'Minerva.Transition.Adapter.Hard.enc_init_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.enc_init_of_le

/-- info: 'Minerva.Transition.Adapter.Hard.enc_init_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.enc_init_min

/-- info: 'Minerva.Transition.Adapter.Hard.iStep_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iStep_pos

/-- info: 'Minerva.Transition.Adapter.Hard.aInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aInv

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_first

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_succ

/-- info: 'Minerva.Transition.Adapter.Hard.run_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.run_succ

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.flag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.flag_eq

/-- info: 'Minerva.Transition.Adapter.Hard.iRun_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iRun_init

/-- info: 'Minerva.Transition.Adapter.Hard.iRun_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iRun_off

/-- info: 'Minerva.Transition.Adapter.Hard.eStep_quiet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eStep_quiet

/-- info: 'Minerva.Transition.Adapter.Hard.eRun_off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eRun_off

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_quiet

/-- info: 'Minerva.Transition.Adapter.Hard.aRun_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aRun_quiet

/-- info: 'Minerva.Transition.Adapter.Hard.aRun_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aRun_adj

/-- info: 'Minerva.Transition.Adapter.Hard.flag_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flag_init

/-- info: 'Minerva.Transition.Adapter.Hard.flag_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flag_adj

/-- info: 'Minerva.Transition.Adapter.Hard.Covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Covers

/-- info: 'Minerva.Transition.Adapter.Hard.covers_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.covers_of_good

/-- info: 'Minerva.Transition.Adapter.Hard.flag_false_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.flag_false_of_covers

/-- info: 'Minerva.Transition.Adapter.Hard.eq_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eq_of_flags

/-- info: 'Minerva.Transition.Adapter.Hard.forced_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forced_zero

/-- info: 'Minerva.Transition.Adapter.Hard.forced_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forced_succ

/-- info: 'Minerva.Transition.Adapter.Hard.forced_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forced_of_covers

/-- info: 'Minerva.Transition.Adapter.Hard.forcedResponse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forcedResponse

/-- info: 'Minerva.Transition.Adapter.Hard.forcedResponseAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forcedResponseAll

/-- info: 'Minerva.Transition.Adapter.Hard.firstHaltMemoryLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.firstHaltMemoryLowerBound

/-- info: 'Minerva.Transition.Adapter.Hard.theoremN_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.theoremN_of_witness

import Minerva.Transition.AdapterForcing

set_option autoImplicit false

/-!
# Finite completion for the hard family

 over the generic adapter model, continued from `Minerva.Transition.AdapterForcing`. An
adapter of the hard instance is good exactly when it answers each trigger with the
configuration stream of the source. A halt gives such an adapter with finitely many
memories. With a finite control type, the hard family is in the fragment `HardShape`.

Definitions. `CSt.toH` projects a state of C to a state of H. `SelfQuiet M inp T` says that
no self-guessing round of T finds a violation, on any two observation streams.
`Rounds.lastFlag` is the flag of the last round. `IInv` and `AInv` are the invariants of
the initial and the successor checks on self-guessing rounds. `TraceMem t K` is the memory
of the trace adapter: a time up to `t`, and a waiting phase or an emission position up to
`K`. `trace M inp t K` waits for a trigger, answers with the header of the configuration at
the time of the trigger, and then emits the pairs of that configuration.
`TapeBound M inp t K` says that the configurations up to time `t` are blank beyond distance
`K`. `ISt.Within n` bounds the position of the initial check by `n`; `HSt.Within` and
`CSt.Within` apply it to each state of D in a state. `DCode Q n` codes the states of D
within `n`, and `DSt.ofCode` decodes them.

Proofs. `hRun_of_laneRun`: a lane run projects to a run of H, so C x T admits no word that
H refuses, for every T. `hardOf_valid` and `hardOf_lawful`: H and C x T are well formed at
the anchor, for every T. `hardOf_markedLanguagesEqual`: no state has a mark, and no state
is terminal. `good_iff_covers`: `Good` is the inclusion `Covers`. `covers_of_selfQuiet`: a
self-quiet adapter covers H; the dummy lane takes each word without `pass`, and a lane with
a discrepancy takes each word with `pass`. `selfQuiet_of_response`: an adapter with the
genuine responses is self-quiet, by the three invariants. `good_iff_response`: `Good` is the
genuine response, for every memory type. `response_trace`: the trace adapter of a halt at
`t` has the genuine responses. `response_relabel`, `good_relabel`, and
`hardOf_goodRelabel`: a renaming of the memories keeps the responses and `Good`.
`exactWithin_trace`: after a halt at `t`, the trace adapter is good with `(t + 1) * (K + 2)`
memories, where `K` bounds the tapes up to time `t`. `haltingWitness`, `haltingWitnessAll`,
and `theoremN` follow; `theoremN` proves `TheoremN` as stated. `response_of_check` reduces
the genuine response to a finite check. The lower bound `t + 1` of
`firstHaltMemoryLowerBound` is not attained in general, and the bound
`(t + 1) * (K + 2)` of `exactWithin_trace` is not least: for `zigzag`, it gives 15, and
the least count is 6 (`zigzag_least`); see `Minerva.Transition.AdapterHardExamples`.
`leastMemory` of `Minerva.Transition.AdapterLeast` gives the least count of every halting
hard instance.

Proofs of the fragment. `Out.finite`, `ESt.finite`, `ASt.finite`, and `Lane.finite`: the
carriers of D and C other than the initial check are finite when the control type is
finite. `DSt Q` is not a finite type: the initial check holds a position in `ℕ`. `iStep`
caps the position at `inp.length + 1`, so D is finite only within this bound.
`HSt.finite_within` and `CSt.finite_within`: the states within `n` form finite sets. With
`d = (n + 3) * 3 * (4 * |Q| + 26)` codes of D within `n`, H has `3 * d + 4` states within
`n`, and C has `18 * d + 24 * d * (2 * |Q| + 4) + 5`. `hNext_within`, `cNext_within`, and
`plantStep_within`: the rows keep the initial check within `inp.length + 1`.
`finite_reach_canonical` and `finite_reach_plant`: H and C reach finitely many states.
`finite_reach_canonical_iff`: H reaches finitely many states exactly when the control type
is finite. `plant_nonLetter_nonLetter`: no non-Letter row follows a non-Letter row.
`plant_microstepsBounded` gives the bound 1, and `plant_not_microstepsBounded_zero` refutes
the bound 0. `plant_chooseAlone`: each Choose row is alone at its state. `hardOf_hardShape`
and `hardInstanceShape`: with a finite control type, every hard instance is in the fragment
with the bound 1; `hardInstanceShape` proves `HardInstanceShape` as stated.
`noComputableCutoffOn_hardShape`: Theorem N over the fragment, for a size that is
computable along the hard family.

Stated, proof owed. The module states no new proposition. The content of `theoremN` rests
on `SourceExists` of `Minerva.Transition.AdapterHard`: one fixed machine with `Universal`
and `ClockComputable`. The content of `noComputableCutoffOn_hardShape` needs such a source
with a finite control type. `Minerva.Transition.AdapterSource` proves both
(`sourceExists`, `sourceExistsFinite`), and its `theoremN_content` states Theorem N with
content.

Evaluations. The module carries none.
-/

namespace Minerva.Transition.Adapter.Hard

open Turing OpenLanguage

/-! ## The two languages, for every adapter -/

section Structure

/-- The state of H under a state of C: the lane and the discrepancy flag are forgotten.
A Choose state goes to its pending publication. -/
def CSt.toH {Q : Type} : CSt Q → HSt Q
  | .init => .await DSt.init
  | .await _ d _ => .await d
  | .sel _ d bad _ _ _ => .pub d bad
  | .pub _ d bad _ => .pub d bad
  | .modeP => .modeP
  | .modeF => .modeF
  | .pubP => .pubP
  | .pubF => .pubF

/-- A verdict is `pass` or `fail`. -/
theorem Lane.verdict_cases {Q : Type} (j : Lane) (e : Bool) :
    j.verdict e = (.pass : Lt Q) ∨ j.verdict e = (.fail : Lt Q) := by
  cases j <;> cases e <;> simp [Lane.verdict]

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- One lane step is one row of H under `CSt.toH`. -/
theorem hNext_toH {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p p' : CSt Q × Mem} {a : Lt Q} (h : laneStep M inp T p a = some p') :
    hNext M inp p.1.toH a = some p'.1.toH := by
  obtain ⟨c, m⟩ := p
  rw [laneStep_eq] at h
  rcases hc : cNext M inp c a with _ | c'
  · simp [hc] at h
  simp only [hc, Option.map_some, Option.some.injEq] at h
  subst h
  cases c with
  | init => simp [cNext_init] at hc
  | sel => simp [cNext_sel] at hc
  | await j d e =>
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      simp only [cNext, Option.some.injEq] at hc
      subst hc
      simp [settle, cTarget, CSt.toH, hNext]
    | _ => simp [cNext] at hc
  | pub j d bad e =>
    cases bad with
    | false =>
      cases a <;> simp [cNext] at hc
      subst hc
      simp [settle, CSt.toH, hNext]
    | true =>
      simp only [cNext] at hc
      split at hc
      · rename_i hv
        simp only [Option.some.injEq] at hc
        subst hc hv
        rcases Lane.verdict_cases (Q := Q) j e with h' | h' <;> rw [h'] <;>
          simp [settle, CSt.toH, hNext]
      · simp at hc
  | modeP => cases a <;> simp [cNext] at hc; subst hc; simp [settle, CSt.toH, hNext]
  | modeF => cases a <;> simp [cNext] at hc; subst hc; simp [settle, CSt.toH, hNext]
  | pubP => cases a <;> simp [cNext] at hc; subst hc; simp [settle, CSt.toH, hNext]
  | pubF => cases a <;> simp [cNext] at hc; subst hc; simp [settle, CSt.toH, hNext]

/-- A lane run projects to the run of H on the same word. So C x T admits no word that H
refuses, for every T. -/
theorem hRun_of_laneRun {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {j : Lane} {w : List (Lt Q)} {p : CSt Q × Mem} (h : laneRun M inp T j w = some p) :
    hRun M inp w = some p.1.toH := by
  induction w using List.reverseRecOn generalizing p with
  | nil =>
    obtain rfl : (CSt.await j DSt.init false, T.init ()) = p := Option.some.inj h
    rfl
  | append_singleton w a ih =>
    rw [laneRun_concat] at h
    rcases h₀ : laneRun M inp T j w with _ | p₀
    · simp [h₀] at h
    simp only [h₀, Option.bind_some] at h
    rw [hRun_concat, ih h₀, Option.bind_some]
    exact hNext_toH h

/-- Every state of H has a row. -/
theorem hNext_exists (M : TM0.Machine Bool Q) (inp : List Bool) (s : HSt Q) :
    ∃ a q, hNext M inp s a = some q := by
  cases s with
  | await d => exact ⟨.data false false (.pair false false) (.pair false false), _, rfl⟩
  | pub d bad =>
    cases bad
    · exact ⟨.ok, _, rfl⟩
    · exact ⟨.pass, _, rfl⟩
  | modeP => exact ⟨.data false false (.pair false false) (.pair false false), _, rfl⟩
  | modeF => exact ⟨.data false false (.pair false false) (.pair false false), _, rfl⟩
  | pubP => exact ⟨.pass, _, rfl⟩
  | pubF => exact ⟨.fail, _, rfl⟩

/-- H is well formed at the anchor. It is receptive against `legal`, because `hNext` is a
function; it has no silent row and no terminal state. -/
theorem hardOf_valid (M : TM0.Machine Bool Q) (inp : List Bool) : (hardOf M inp).Valid := by
  intro a ha
  rw [show (hardOf M inp).anchors = {anchor} from rfl, Set.mem_singleton_iff] at ha
  subst ha
  refine ⟨fun w p hp _ x => ?_, fun _ _ _ _ _ _ q hq => hq, fun _ p _ => ?_,
    fun _ p _ l => ?_, fun _ p _ ht => ?_⟩
  · show isInput x ∧ ((canonical M inp).system isInput).Open anchor.canonical (w ++ [x]) ↔
      isInput x ∧ ∃ q, hNext M inp p x = some q
    rw [open_canonical_iff, hRun_concat, hRun_of_reach hp, Option.bind_some,
      Option.isSome_iff_exists]
  · exact Acc.intro p fun q ⟨_, hq⟩ => (hq : False).elim
  · cases l with
    | none => exact Set.finite_empty.subset fun q hq => (hq : False).elim
    | some a =>
      exact Set.Subsingleton.finite fun q hq q' hq' =>
        Option.some.inj ((hq : hNext M inp p a = some q).symm.trans hq')
  · obtain ⟨b, q, hq⟩ := hNext_exists M inp p
    exact (ht (some b) q hq).elim

/-- A state of C x T is quiescent exactly when its plant state is neither the start nor a
Choose state. -/
theorem quiescent_iff {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p : CSt Q × Mem} :
    (product isInput (plant M inp) T).Quiescent p ↔
      p.1 ≠ .init ∧ ∀ j d bad e z b, p.1 ≠ .sel j d bad e z b := by
  constructor
  · intro h
    refine ⟨fun h0 => h (.await .dummy DSt.init false, p.2) ?_,
      fun j d bad e z b h1 => h (settle T p) ?_⟩
    · exact silentProduct_plant.mpr (Or.inl ⟨h0, .dummy, rfl⟩)
    · exact silentProduct_plant.mpr (Or.inr ⟨j, d, bad, e, z, b, h1, rfl⟩)
  · rintro ⟨h0, h1⟩ q hq
    rcases silentProduct_plant.mp hq with ⟨h, -⟩ | ⟨j, d, bad, e, z, b, h, -⟩
    · exact h0 h
    · exact h1 j d bad e z b h

/-- A letter step of C x T is a Letter row of C with the memory kept. -/
theorem enables_product_iff {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p : CSt Q × Mem} {a : Lt Q} :
    (product isInput (plant M inp) T).Enables p a ↔ (cNext M inp p.1 a).isSome = true := by
  constructor
  · rintro ⟨q, hq, -⟩
    rw [show cNext M inp p.1 a = some q.1 from hq]
    rfl
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨(c, p.2), hc, rfl⟩

/-- A state with a Letter row is quiescent. -/
theorem quiescent_of_enables {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p : CSt Q × Mem} {a : Lt Q} (h : (cNext M inp p.1 a).isSome = true) :
    (product isInput (plant M inp) T).Quiescent p := by
  refine quiescent_iff.mpr ⟨fun h0 => ?_, fun j d bad e z b h1 => ?_⟩
  · rw [h0, cNext_init] at h
    exact absurd h (by simp)
  · rw [h1, cNext_sel] at h
    exact absurd h (by simp)

/-- The target of a silent step of C x T is quiescent: C has at most one silent microstep
between two letters. -/
theorem quiescent_of_silent {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {p q : CSt Q × Mem} (h : silentProduct (plant M inp) T p q) :
    (product isInput (plant M inp) T).Quiescent q := by
  rcases silentProduct_plant.mp h with ⟨-, j, rfl⟩ | ⟨j, d, bad, e, z, b, hp, rfl⟩
  · exact quiescent_iff.mpr ⟨by simp, fun _ _ _ _ _ _ => by simp⟩
  · obtain ⟨c, m⟩ := p
    simp only at hp
    subst hp
    exact quiescent_iff.mpr ⟨by simp [settle, cTarget], fun _ _ _ _ _ _ => by
      simp [settle, cTarget]⟩

omit [Inhabited Q] in
/-- `settle` keeps a state that is not a Choose state. -/
theorem settle_of_ne {T : Adapter Q Mem} {p : CSt Q × Mem}
    (h : ∀ j d bad e z b, p.1 ≠ .sel j d bad e z b) : settle T p = p := by
  obtain ⟨c, m⟩ := p
  cases c with
  | sel j d bad e z b => exact absurd rfl (h j d bad e z b)
  | _ => rfl

/-- At a state that is neither the start nor a Choose state, C and H enable the same DATA
letters. -/
theorem cNext_data_iff {M : TM0.Machine Bool Q} {inp : List Bool} {c : CSt Q}
    (h0 : c ≠ .init) (h1 : ∀ j d bad e z b, c ≠ .sel j d bad e z b) (a₁ a₂ : Bool)
    (b₁ b₂ : Out Q) :
    (cNext M inp c (.data a₁ a₂ b₁ b₂)).isSome =
      (hNext M inp c.toH (.data a₁ a₂ b₁ b₂)).isSome := by
  cases c with
  | init => exact absurd rfl h0
  | sel j d bad e z b => exact absurd rfl (h1 j d bad e z b)
  | pub j d bad e =>
    cases bad
    · rfl
    · rcases Lane.verdict_cases (Q := Q) j e with hv | hv <;> simp [cNext, hv, CSt.toH, hNext]
  | _ => rfl

/-- Every state of C x T has a step. -/
theorem product_exists_step (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem)
    (p : CSt Q × Mem) : ∃ l q, (product isInput (plant M inp) T).lts.step p l q := by
  have hl : ∀ a, (cNext M inp p.1 a).isSome = true →
      ∃ l q, (product isInput (plant M inp) T).lts.step p l q := fun a ha => by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
    exact ⟨some a, (c, p.2), hc, rfl⟩
  obtain ⟨c, m⟩ := p
  cases c with
  | init => exact ⟨none, _, silentProduct_plant.mpr (Or.inl ⟨rfl, .dummy, rfl⟩)⟩
  | sel j d bad e z b =>
    exact ⟨none, _, silentProduct_plant.mpr (Or.inr ⟨j, d, bad, e, z, b, rfl, rfl⟩)⟩
  | await j d e => exact hl (.data false false (.pair false false) (.pair false false)) rfl
  | pub j d bad e =>
    cases bad
    · exact hl .ok rfl
    · exact hl (j.verdict e) (by simp [cNext])
  | modeP => exact hl (.data false false (.pair false false) (.pair false false)) rfl
  | modeF => exact hl (.data false false (.pair false false) (.pair false false)) rfl
  | pubP => exact hl .pass rfl
  | pubF => exact hl .fail rfl

/-- C x T is well formed at the anchor, for every adapter T: receptive against `legal`,
inputs at quiescent states, at most one silent microstep, finite branching, and no terminal
state. -/
theorem hardOf_lawful (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) :
    (hardOf M inp).Lawful T := by
  intro a ha
  rw [show (hardOf M inp).anchors = {anchor} from rfl, Set.mem_singleton_iff] at ha
  subst ha
  refine ⟨fun w p hp hq x => ?_, fun _ p _ x _ hx => quiescent_of_enables
    (enables_product_iff.mp hx), fun _ p _ => ?_, fun _ p _ l => ?_, fun _ p _ ht => ?_⟩
  · show isInput x ∧ ((canonical M inp).system isInput).Open anchor.canonical (w ++ [x]) ↔
      isInput x ∧ (product isInput (plant M inp) T).Enables p x
    obtain ⟨h0, h1⟩ := quiescent_iff.mp hq
    rcases laneRun_of_reach hp with ⟨-, rfl⟩ | ⟨j, hj⟩
    · exact absurd rfl h0
    rw [settle_of_ne h1] at hj
    rw [open_canonical_iff, hRun_concat, hRun_of_laneRun hj, Option.bind_some,
      enables_product_iff]
    cases x with
    | data a₁ a₂ b₁ b₂ => rw [cNext_data_iff h0 h1]
    | _ => simp [isInput, Lt.isData]
  · refine Acc.intro p fun q ⟨_, hpq⟩ => Acc.intro q fun r ⟨_, hqr⟩ => ?_
    exact (quiescent_of_silent hpq r hqr).elim
  · cases l with
    | none =>
      refine (((((Set.finite_singleton (settle T p)).insert
        (CSt.await .two DSt.init false, p.2)).insert
        (CSt.await .one DSt.init false, p.2)).insert
        (CSt.await .dummy DSt.init false, p.2))).subset fun q hq => ?_
      rcases silentProduct_plant.mp hq with ⟨-, j, rfl⟩ | ⟨-, -, -, -, -, -, -, rfl⟩
      · cases j <;> simp
      · simp
    | some a =>
      exact Set.Subsingleton.finite fun q hq q' hq' => Prod.ext
        (Option.some.inj ((hq.1 : cNext M inp p.1 a = some q.1).symm.trans hq'.1))
        (hq.2.trans hq'.2.symm)
  · obtain ⟨l, q, hq⟩ := product_exists_step M inp T p
    exact (ht l q hq).elim

/-- The marked languages agree: no state of H or of C carries a mark. -/
theorem hardOf_markedLanguagesEqual (M : TM0.Machine Bool Q) (inp : List Bool)
    (T : Adapter Q Mem) :
    MarkedLanguagesEqual ((canonical M inp).system isInput) anchor.canonical
      (product isInput (plant M inp) T) (anchor.start T) := fun _ _ =>
  ⟨fun ⟨_, _, _, h⟩ => by simp [Canonical.system, canonical] at h,
    fun ⟨_, _, _, h⟩ => by simp [product, plant] at h⟩

/-- A covering adapter is good. With `covers_of_good`, `Good` is the inclusion of the open
language of H in the open language of C x T. -/
theorem good_of_covers {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) : (hardOf M inp).Good T := by
  haveI : Nonempty (Lt Q) := ⟨.ok⟩
  refine Instance.good_iff.mpr ⟨hardOf_valid M inp, hardOf_lawful M inp T, fun a ha => ?_⟩
  rw [show (hardOf M inp).anchors = {anchor} from rfl, Set.mem_singleton_iff] at ha
  subst ha
  refine ⟨fun w => ⟨fun hw => ?_, fun hw => ?_⟩, hardOf_markedLanguagesEqual M inp T⟩
  · exact open_product_iff.mpr (hC w (open_canonical_iff.mp hw))
  · obtain ⟨j, hj⟩ := open_product_iff.mp hw
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hj
    exact open_canonical_iff.mpr (by rw [hRun_of_laneRun hp]; rfl)

/-- `Good` is `Covers`. -/
theorem good_iff_covers {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} :
    (hardOf M inp).Good T ↔ Covers M inp T :=
  ⟨covers_of_good, good_of_covers⟩

end Structure

/-! ## Covering from self-quiet guesses -/

section Cover

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- No self-guessing round of T finds a violation, on any two observation streams. -/
def SelfQuiet (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem) : Prop :=
  ∀ z₁ z₂ i, (selfRounds T z₁ z₂).flag M inp i = false

/-- At `N`, the flag of round `N - 1`, the last of the first `N` rounds; `false` at
`N = 0`. -/
def Rounds.lastFlag (M : TM0.Machine Bool Q) (inp : List Bool) (ρ : Rounds Q) : ℕ → Bool
  | 0 => false
  | n + 1 => ρ.flag M inp n

/-- A covering adapter is self-quiet: by `flag_false_of_covers`, no round is the first
violation. -/
theorem selfQuiet_of_covers {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hC : Covers M inp T) : SelfQuiet M inp T := fun z₁ z₂ i =>
  Nat.strong_induction_on i fun N ih => flag_false_of_covers hC z₁ z₂ N ih

omit [DecidableEq Q] [Inhabited Q] in
/-- A word has no verdict letter, or it splits at its first verdict letter. -/
theorem live_or_split (w : List (Lt Q)) :
    (∀ l ∈ w, l ≠ .pass ∧ l ≠ .fail) ∨
      ∃ u l v, w = u ++ l :: v ∧ (∀ x ∈ u, x ≠ .pass ∧ x ≠ .fail) ∧ (l = .pass ∨ l = .fail) := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons a w ih =>
    by_cases ha : a = .pass ∨ a = .fail
    · exact Or.inr ⟨[], a, w, rfl, by simp, ha⟩
    · have ha' : a ≠ .pass ∧ a ≠ .fail := not_or.mp ha
      rcases ih with h | ⟨u, l, v, rfl, hu, hl⟩
      · exact Or.inl fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ ha') (h l)
      · exact Or.inr ⟨a :: u, l, v, rfl,
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha') (hu x), hl⟩

/-- Every lane of C x T admits every word that H admits and that has no verdict. -/
theorem laneRun_of_live {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (j : Lane) {u : List (Lt Q)} (hu : ∀ l ∈ u, l ≠ .pass ∧ l ≠ .fail)
    (h : (hRun M inp u).isSome = true) : (laneRun M inp T j u).isSome = true := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have hu' : ∀ l ∈ u, l ≠ .pass ∧ l ≠ .fail := fun l hl => hu l (List.mem_append_left _ hl)
    have ha := hu a (by simp)
    obtain ⟨⟨c, m⟩, hp⟩ := Option.isSome_iff_exists.mp (ih hu' (hRun_isSome_of_concat h))
    obtain ⟨-, hc⟩ := laneRun_live hu' hp
    rw [laneRun_concat, hp, Option.bind_some]
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      obtain ⟨-, hd⟩ := (admits_data_iff hu' a₁ a₂ b₁ b₂).mp h
      rw [hc, if_neg (by simp [hd])]
      rfl
    | ok =>
      obtain ⟨-, hd, hb⟩ := (admits_ok_iff hu').mp h
      rw [hc, if_pos hd, hb]
      rfl
    | pass => exact absurd rfl ha.1
    | fail => exact absurd rfl ha.2

/-- From a mode state, a lane of C x T admits every continuation that H admits from the
same mode. -/
theorem foldlM_mode_isSome {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} :
    ∀ (v : List (Lt Q)) (c : CSt Q) (m : Mem), (c = .modeP ∨ c = .modeF ∨ c = .pubP ∨ c = .pubF) →
      (v.foldlM (hNext M inp) c.toH).isSome = true →
        (v.foldlM (laneStep M inp T) (c, m)).isSome = true
  | [], _, _, _, _ => rfl
  | a :: v, c, m, hc, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h ⊢
    rcases hc with rfl | rfl | rfl | rfl <;> cases a <;>
      simp only [CSt.toH, hNext, laneStep, cNext, Option.bind_some, Option.bind_none,
        Option.isSome_none, Bool.false_eq_true] at h ⊢
    · exact foldlM_mode_isSome v .pubP m (by simp) h
    · exact foldlM_mode_isSome v .pubF m (by simp) h
    · exact foldlM_mode_isSome v .modeP m (by simp) h
    · exact foldlM_mode_isSome v .modeF m (by simp) h

omit [DecidableEq Q] [Inhabited Q] in
/-- The private values after a DATA letter. -/
theorem Lane.values_data (j : Lane) (w : List (Lt Q)) (a₁ a₂ : Bool) (b₁ b₂ : Out Q) :
    j.values (w ++ [.data a₁ a₂ b₁ b₂]) = j.values w ++ [j.z a₁ a₂] := by
  simp [Lane.values, List.filterMap_append]

omit [DecidableEq Q] [Inhabited Q] in
/-- A letter that is not DATA adds no private value. -/
theorem Lane.values_other (j : Lane) (w : List (Lt Q)) (l : Lt Q) (hl : l.isData = false) :
    j.values (w ++ [l]) = j.values w := by
  cases l <;> simp_all [Lane.values, List.filterMap_append, Lt.isData]

/-- The rounds of a word against two streams that extend its private values on lanes one
and two. When neither lane records a discrepancy, the guesses of the word are the outputs of
T, and D runs on the word as on the self-guessing rounds of T. -/
theorem monitorOf_of_flags (M : TM0.Machine Bool Q) (inp : List Bool) (T : Adapter Q Mem)
    (z₁ z₂ : ℕ → Bool) (w : List (Lt Q))
    (h₁ : ∀ i (h : i < (Lane.one.values w).length), (Lane.one.values w)[i] = z₁ i)
    (h₂ : ∀ i (h : i < (Lane.two.values w).length), (Lane.two.values w)[i] = z₂ i)
    (hf₁ : flagOf T .one w = false) (hf₂ : flagOf T .two w = false) :
    (Lane.two.values w).length = (Lane.one.values w).length ∧
      memOf T .one w = memSeq T z₁ (Lane.one.values w).length ∧
      memOf T .two w = memSeq T z₂ (Lane.one.values w).length ∧
      monitorOf M inp w = ((selfRounds T z₁ z₂).monitor M inp (Lane.one.values w).length,
        (selfRounds T z₁ z₂).lastFlag M inp (Lane.one.values w).length) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | append_singleton w a ih =>
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      have e₁ : Lane.one.values (w ++ [.data a₁ a₂ b₁ b₂]) = Lane.one.values w ++ [a₁] :=
        Lane.values_data _ _ _ _ _ _
      have e₂ : Lane.two.values (w ++ [.data a₁ a₂ b₁ b₂]) = Lane.two.values w ++ [a₂] :=
        Lane.values_data _ _ _ _ _ _
      rw [e₁] at h₁ ⊢
      rw [e₂] at h₂ ⊢
      rw [flagOf_concat] at hf₁ hf₂
      simp only [flagStep, Bool.or_eq_false_iff] at hf₁ hf₂
      have h₁' : ∀ i (h : i < (Lane.one.values w).length), (Lane.one.values w)[i] = z₁ i :=
        fun i hi => by rw [← h₁ i (by simp; omega), List.getElem_append_left hi]
      have h₂' : ∀ i (h : i < (Lane.two.values w).length), (Lane.two.values w)[i] = z₂ i :=
        fun i hi => by rw [← h₂ i (by simp; omega), List.getElem_append_left hi]
      obtain ⟨hl, hm₁, hm₂, hmon⟩ := ih h₁' h₂' hf₁.1 hf₂.1
      have ha₁ : a₁ = z₁ (Lane.one.values w).length := by
        rw [← h₁ _ (by simp)]; simp
      have ha₂ : a₂ = z₂ (Lane.one.values w).length := by
        rw [← hl, ← h₂ _ (by simp)]; simp
      have hc₁ : (T.choose (memSeq T z₁ (Lane.one.values w).length) () a₁).1 = b₁ := by
        simpa [Lane.z, Lane.guess, hm₁] using hf₁.2
      have hc₂ : (T.choose (memSeq T z₂ (Lane.one.values w).length) () a₂).1 = b₂ := by
        simpa [Lane.z, Lane.guess, hm₂] using hf₂.2
      have hb₁ : b₁ = outSeq T z₁ (Lane.one.values w).length := by rw [outSeq, ← ha₁, hc₁]
      have hb₂ : b₂ = outSeq T z₂ (Lane.one.values w).length := by rw [outSeq, ← ha₂, hc₂]
      refine ⟨by simp [hl], ?_, ?_, ?_⟩
      · rw [memOf_concat]
        simp only [flagStep, Lane.z, List.length_append, List.length_singleton]
        rw [hm₁, ha₁]
        rfl
      · rw [memOf_concat]
        simp only [flagStep, Lane.z, List.length_append, List.length_singleton]
        rw [hm₂, ha₂]
        rfl
      · rw [monitorOf_concat, hmon]
        simp only [List.length_append, List.length_singleton, monitorStep]
        rw [ha₁, ha₂, hb₁, hb₂]
        rfl
    | _ =>
      rw [Lane.values_other .one _ _ rfl] at h₁ ⊢
      rw [Lane.values_other .two _ _ rfl] at h₂ ⊢
      rw [flagOf_concat] at hf₁ hf₂
      obtain ⟨hl, hm₁, hm₂, hmon⟩ := ih h₁ h₂ hf₁ hf₂
      refine ⟨hl, ?_, ?_, ?_⟩
      · rw [memOf_concat]; exact hm₁
      · rw [memOf_concat]; exact hm₂
      · rw [monitorOf_concat, hmon]; rfl

/-- Under a self-quiet adapter, a word on which neither lane records a discrepancy ends with
no violation. -/
theorem monitor_false_of_flags {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hQ : SelfQuiet M inp T) (w : List (Lt Q)) (hf₁ : flagOf T .one w = false)
    (hf₂ : flagOf T .two w = false) : (monitorOf M inp w).2 = false := by
  obtain ⟨-, -, -, h⟩ := monitorOf_of_flags M inp T (fun i => (Lane.one.values w).getD i false)
    (fun i => (Lane.two.values w).getD i false) w
    (fun i hi => (List.getD_eq_getElem _ _ hi).symm)
    (fun i hi => (List.getD_eq_getElem _ _ hi).symm) hf₁ hf₂
  rw [h]
  cases (Lane.one.values w).length with
  | zero => rfl
  | succ n => exact hQ _ _ n

/-- A self-quiet adapter covers H. The dummy lane admits every word of H with no `pass`. A
word with `pass` publishes it after a violation, and a lane with a discrepancy publishes
`pass` there. With no discrepancy on lanes one and two, the rounds are self-guessing and
find no violation. -/
theorem covers_of_selfQuiet {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hQ : SelfQuiet M inp T) : Covers M inp T := by
  intro w hw
  rcases live_or_split w with hl | ⟨u, l, v, rfl, hu, hl⟩
  · exact ⟨.dummy, laneRun_of_live .dummy hl hw⟩
  have hu₀ : (hRun M inp u).isSome = true := by
    rw [hRun_append] at hw
    cases h : hRun M inp u <;> simp_all
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hu₀
  have hsl := hRun_live hu hs
  have hul : (hRun M inp (u ++ [l])).isSome = true := by
    rw [hRun_append, hs, Option.bind_some] at hw
    rw [hRun_concat, hs, Option.bind_some]
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hw
    cases h : hNext M inp s l <;> simp_all
  obtain ⟨-, hd, hb⟩ : (hRun M inp u).isSome = true ∧ u.getLast?.any Lt.isData = true ∧
      (monitorOf M inp u).2 = true := by
    rcases hl with rfl | rfl
    · exact (admits_pass_iff hu).mp hul
    · exact (admits_fail_iff hu).mp hul
  obtain ⟨j, hj⟩ : ∃ j : Lane, l = j.verdict (flagOf T j u) := by
    rcases hl with rfl | rfl
    · cases h₁ : flagOf T .one u
      · cases h₂ : flagOf T .two u
        · exact absurd (monitor_false_of_flags hQ u h₁ h₂) (by simp [hb])
        · exact ⟨.two, by simp [h₂, Lane.verdict]⟩
      · exact ⟨.one, by simp [h₁, Lane.verdict]⟩
    · exact ⟨.dummy, rfl⟩
  refine ⟨j, ?_⟩
  obtain ⟨⟨c, m⟩, hp⟩ := Option.isSome_iff_exists.mp (laneRun_of_live (T := T) j hu hu₀)
  obtain ⟨-, hc⟩ := laneRun_live hu hp
  rw [if_pos hd, hb] at hc
  subst hc
  have hmode : ∀ x : Lt Q, (x = .pass ∨ x = .fail) →
      ((if x = .pass then CSt.modeP else CSt.modeF : CSt Q) = .modeP ∨
        (if x = .pass then CSt.modeP else CSt.modeF : CSt Q) = .modeF ∨
        (if x = .pass then CSt.modeP else CSt.modeF : CSt Q) = .pubP ∨
        (if x = .pass then CSt.modeP else CSt.modeF : CSt Q) = .pubF) := fun x _ => by
    split <;> simp
  rw [laneRun, List.foldlM_append, ← laneRun, hp]
  simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons]
  rw [laneStep_eq]
  simp only [cNext, if_pos hj, Option.map_some, Option.bind_some]
  have hset : settle T ((if l = .pass then CSt.modeP else CSt.modeF : CSt Q), m) =
      ((if l = .pass then CSt.modeP else CSt.modeF : CSt Q), m) := by split <;> rfl
  rw [hset]
  refine foldlM_mode_isSome v _ m (hmode l hl) ?_
  rw [hRun_append, hs, Option.bind_some, hsl] at hw
  simp only [liveState, if_pos hd, hb, List.foldlM_cons, Option.bind_eq_bind] at hw
  rcases hl with rfl | rfl <;> simpa [hNext, CSt.toH] using hw

end Cover

/-! ## The genuine response makes an adapter self-quiet -/

section Quiet

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

omit [DecidableEq Q] [Inhabited Q] in
/-- The memory on a stream reads only the earlier values. -/
theorem memSeq_congr (T : Adapter Q Mem) {z z' : ℕ → Bool} :
    ∀ {i : ℕ}, (∀ j < i, z j = z' j) → memSeq T z i = memSeq T z' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [memSeq]
    rw [memSeq_congr T fun j hj => h j (by omega), h i (by omega)]

omit [DecidableEq Q] [Inhabited Q] in
/-- The output on a stream reads only the values up to its round. -/
theorem outSeq_congr (T : Adapter Q Mem) {z z' : ℕ → Bool} {i : ℕ}
    (h : ∀ j ≤ i, z j = z' j) : outSeq T z i = outSeq T z' i := by
  unfold outSeq
  rw [memSeq_congr T fun j hj => h j hj.le, h i le_rfl]

omit [DecidableEq Q] [Inhabited Q] in
/-- A stream that agrees with the trigger stream of `n` up to round `n + k` gives the
response to `n`. -/
theorem outSeq_window (T : Adapter Q Mem) (z : ℕ → Bool) (n k : ℕ)
    (h : ∀ j < n + k + 1, z j = triggerAt n j) : outSeq T z (n + k) = response T n k := by
  rw [outSeq_congr T fun j hj => h j (by omega), outSeq_triggerAt]

/-- A property of the rounds before `i` and of round `i` holds before `i + 1`. -/
theorem forall_lt_succ {P : ℕ → Prop} {i : ℕ} (h : ∀ j < i, P j) (hi : P i) :
    ∀ j < i + 1, P j :=
  fun j hj => (Nat.lt_add_one_iff_lt_or_eq.mp hj).elim (h j) fun e => e ▸ hi

/-- A trigger stream is waiting away from its trigger. -/
theorem triggerAt_of_ne {n j : ℕ} (h : j ≠ n) : triggerAt n j = false := by
  simp [triggerAt, h]

/-- A trigger stream triggers at its trigger. -/
theorem triggerAt_self (n : ℕ) : triggerAt n n = true := by
  simp [triggerAt]

/-- The invariant of the initial check on self-guessing rounds: off, at the start before
round 0, or after a trigger at round 0 and no later trigger. -/
def IInv (inp : List Bool) (z₁ : ℕ → Bool) (i : ℕ) (s : ISt) : Prop :=
  s = .off ∨ (i = 0 ∧ s = .start) ∨
    ∃ k, i = k + 1 ∧ s = .pos (min (k + 1) (inp.length + 1)) ∧ ∀ j < i, z₁ j = triggerAt 0 j

/-- One self-guessing round of the initial check keeps `IInv` and does not flag. -/
theorem iStep_self {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hR : ∀ n, response T n = enc (run M inp n)) (z₁ : ℕ → Bool) (i : ℕ) (s : ISt)
    (hs : IInv inp z₁ i s) :
    IInv inp z₁ (i + 1) (iStep (TM0.init inp) (inp.length + 1) s (z₁ i) (outSeq T z₁ i)).1 ∧
      (iStep (TM0.init inp) (inp.length + 1) s (z₁ i) (outSeq T z₁ i)).2 = false := by
  rcases hs with rfl | ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, hw⟩
  · exact ⟨Or.inl rfl, rfl⟩
  · cases hz : z₁ 0
    · exact ⟨Or.inl rfl, rfl⟩
    · have hw : ∀ j < 0 + 1, z₁ j = triggerAt 0 j :=
        forall_lt_succ (fun _ h => absurd h (by omega)) (by rw [hz, triggerAt_self])
      have hb : outSeq T z₁ 0 = enc (TM0.init inp) 0 := by
        rw [outSeq_window T z₁ 0 0 hw, hR]
        rfl
      simp only [iStep, hb, bne_self_eq_false, and_true]
      exact Or.inr (Or.inr ⟨0, rfl, by simp, hw⟩)
  · cases hz : z₁ (k + 1)
    · have hw' := forall_lt_succ hw (by rw [hz, triggerAt_of_ne (by omega)])
      have hb : outSeq T z₁ (k + 1) = enc (TM0.init inp) (k + 1) := by
        have h := outSeq_window T z₁ 0 (k + 1) (by rwa [Nat.zero_add])
        rw [Nat.zero_add] at h
        rw [h, hR]
        rfl
      rw [iStep_pos, hb, bne_self_eq_false]
      exact ⟨Or.inr (Or.inr ⟨k + 1, rfl, rfl, hw'⟩), rfl⟩
    · exact ⟨Or.inl rfl, rfl⟩

omit [Inhabited Q] in
/-- One self-guessing round of the equal check keeps the agreement of the two streams (or
the check is off) and does not flag: on equal streams, T gives equal outputs. -/
theorem eStep_self (T : Adapter Q Mem) (z₁ z₂ : ℕ → Bool) (i : ℕ) (s : ESt)
    (hs : s = .off ∨ ∀ j < i, z₁ j = z₂ j) :
    ((eStep s (z₁ i) (z₂ i) (outSeq T z₁ i) (outSeq T z₂ i)).1 = .off ∨
        ∀ j < i + 1, z₁ j = z₂ j) ∧
      (eStep s (z₁ i) (z₂ i) (outSeq T z₁ i) (outSeq T z₂ i)).2 = false := by
  rcases hs with rfl | hs
  · generalize z₁ i = a₁
    generalize z₂ i = a₂
    cases a₁ <;> cases a₂ <;> exact ⟨Or.inl rfl, rfl⟩
  · by_cases hz : z₁ i = z₂ i
    · have hall := forall_lt_succ hs hz
      have hb : outSeq T z₁ i = outSeq T z₂ i := outSeq_congr T fun j hj => hall j (by omega)
      refine ⟨Or.inr hall, ?_⟩
      rw [hb, ← hz]
      generalize z₁ i = a
      generalize outSeq T z₂ i = b
      cases s <;> cases a <;> simp [eStep]
    · have : eStep s (z₁ i) (z₂ i) (outSeq T z₁ i) (outSeq T z₂ i) = (.off, false) := by
        revert hz
        generalize z₁ i = a₁
        generalize z₂ i = a₂
        intro hz
        cases s <;> cases a₁ <;> cases a₂ <;> simp_all [eStep]
      rw [this]
      exact ⟨Or.inl rfl, rfl⟩

/-- The invariant of the successor check on self-guessing rounds: off; at `pre` with no
trigger yet; buffering the header of time `n` one round after a lane-one trigger at `n`; or
at `aInv` of time `n` and distance `k` after the triggers at `n` and `n + 1`. -/
def AInv (M : TM0.Machine Bool Q) (inp : List Bool) (z₁ z₂ : ℕ → Bool) (i : ℕ) (s : ASt Q) :
    Prop :=
  s = .off ∨ (s = .pre ∧ ∀ j < i, z₁ j = false ∧ z₂ j = false) ∨
    (∃ n, i = n + 1 ∧ (∀ j < i, z₁ j = triggerAt n j) ∧ (∀ j < i, z₂ j = false) ∧
      s = .wait (enc (run M inp n) 0)) ∨
    ∃ n k, i = n + 2 + k ∧ (∀ j < i, z₁ j = triggerAt n j) ∧
      (∀ j < i, z₂ j = triggerAt (n + 1) j) ∧ s = aInv M (run M inp n) k

/-- The successor check stays off. -/
theorem aStep_off (M : TM0.Machine Bool Q) (a₁ a₂ : Bool) (b₁ b₂ : Out Q) :
    aStep M .off a₁ a₂ b₁ b₂ = (.off, false) := by
  cases a₁ <;> cases a₂ <;> rfl

/-- A buffered header turns the successor check off, without a flag, unless lane two alone
triggers. -/
theorem aStep_wait_other (M : TM0.Machine Bool Q) (q : Q) (s : Bool) (a₁ a₂ : Bool)
    (h : ¬ (a₁ = false ∧ a₂ = true)) (b₁ b₂ : Out Q) :
    aStep M (.wait (.header q s)) a₁ a₂ b₁ b₂ = (.off, false) := by
  cases a₁ <;> cases a₂ <;> simp_all <;> rfl

/-- A trigger after the two triggers turns the successor check off, without a flag. -/
theorem aStep_aInv_trigger (M : TM0.Machine Bool Q) (c : TM0.Cfg Bool Q) (k : ℕ) (a₁ a₂ : Bool)
    (h : (a₁ || a₂) = true) (b₁ b₂ : Out Q) :
    aStep M (aInv M c k) a₁ a₂ b₁ b₂ = (.off, false) := by
  unfold aInv
  split
  · cases a₁ <;> cases a₂ <;> simp_all <;> rfl
  · cases a₁ <;> cases a₂ <;> simp_all <;> rfl
  · cases k <;> cases a₁ <;> cases a₂ <;> simp_all <;> rfl
  · cases k <;> cases a₁ <;> cases a₂ <;> simp_all <;> rfl

/-- One self-guessing round of the successor check keeps `AInv` and does not flag. -/
theorem aStep_self {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hR : ∀ n, response T n = enc (run M inp n)) (z₁ z₂ : ℕ → Bool) (i : ℕ) (s : ASt Q)
    (hs : AInv M inp z₁ z₂ i s) :
    AInv M inp z₁ z₂ (i + 1) (aStep M s (z₁ i) (z₂ i) (outSeq T z₁ i) (outSeq T z₂ i)).1 ∧
      (aStep M s (z₁ i) (z₂ i) (outSeq T z₁ i) (outSeq T z₂ i)).2 = false := by
  rcases hs with rfl | ⟨rfl, hq⟩ | ⟨n, rfl, hw₁, hw₂, rfl⟩ | ⟨n, k, rfl, hw₁, hw₂, rfl⟩
  · rw [aStep_off]
    exact ⟨Or.inl rfl, rfl⟩
  · cases h₁ : z₁ i <;> cases h₂ : z₂ i
    · exact ⟨Or.inr (Or.inl ⟨rfl, forall_lt_succ hq ⟨h₁, h₂⟩⟩), rfl⟩
    · exact ⟨Or.inl rfl, rfl⟩
    · have hw : ∀ j < i + 1, z₁ j = triggerAt i j := forall_lt_succ
        (fun j hj => by rw [(hq j hj).1, triggerAt_of_ne (by omega)]) (by rw [h₁, triggerAt_self])
      have hb : outSeq T z₁ i = enc (run M inp i) 0 := by
        rw [← hR]
        exact outSeq_window T z₁ i 0 hw
      refine ⟨Or.inr (Or.inr (Or.inl ⟨i, rfl, hw, forall_lt_succ (fun j hj => (hq j hj).2) h₂,
        ?_⟩)), rfl⟩
      simp only [aStep, hb]
    · exact ⟨Or.inl rfl, rfl⟩
  · by_cases ho : z₁ (n + 1) = false ∧ z₂ (n + 1) = true
    · obtain ⟨h₁, h₂⟩ := ho
      have hw₁' := forall_lt_succ hw₁ (by rw [h₁, triggerAt_of_ne (by omega)])
      have hw₂' : ∀ j < n + 1 + 1, z₂ j = triggerAt (n + 1) j := forall_lt_succ
        (fun j hj => by rw [hw₂ j hj, triggerAt_of_ne (by omega)]) (by rw [h₂, triggerAt_self])
      have hb₁ : outSeq T z₁ (n + 1) = enc (run M inp n) 1 := by
        rw [outSeq_window T z₁ n 1 hw₁', hR]
      have hb₂ : outSeq T z₂ (n + 1) = enc (run M inp (n + 1)) 0 := by
        rw [← hR]
        exact outSeq_window T z₂ (n + 1) 0 hw₂'
      rw [h₁, h₂, hb₁, hb₂, aStep_first, ← run_succ, bne_self_eq_false]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨n, 0, rfl, hw₁', hw₂', rfl⟩)), rfl⟩
    · rw [show enc (run M inp n) 0 = .header (run M inp n).q (run M inp n).Tape.head from rfl,
        aStep_wait_other M _ _ _ _ ho]
      exact ⟨Or.inl rfl, rfl⟩
  · by_cases ho : (z₁ (n + 2 + k) || z₂ (n + 2 + k)) = true
    · rw [aStep_aInv_trigger M _ k _ _ ho]
      exact ⟨Or.inl rfl, rfl⟩
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ho
      obtain ⟨h₁, h₂⟩ := ho
      have hw₁' := forall_lt_succ hw₁ (by rw [h₁, triggerAt_of_ne (by omega)])
      have hw₂' := forall_lt_succ hw₂ (by rw [h₂, triggerAt_of_ne (by omega)])
      have hb₁ : outSeq T z₁ (n + 2 + k) = enc (run M inp n) (k + 2) := by
        rw [show n + 2 + k = n + (k + 2) by omega, outSeq_window T z₁ n (k + 2)
          (fun j hj => hw₁' j (by omega)), hR]
      have hb₂ : outSeq T z₂ (n + 2 + k) = enc (run M inp (n + 1)) (k + 1) := by
        rw [show n + 2 + k = (n + 1) + (k + 1) by omega, outSeq_window T z₂ (n + 1) (k + 1)
          (fun j hj => hw₂' j (by omega)), hR]
      rw [h₁, h₂, hb₁, hb₂, aStep_succ, ← run_succ, bne_self_eq_false]
      exact ⟨Or.inr (Or.inr (Or.inr ⟨n, k + 1, by omega, hw₁', hw₂', rfl⟩)), rfl⟩

/-- An adapter with the genuine responses is self-quiet: the three checks keep their
invariants on every pair of observation streams and never flag. -/
theorem selfQuiet_of_response {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    (hR : ∀ n, response T n = enc (run M inp n)) : SelfQuiet M inp T := by
  intro z₁ z₂ i
  have hinv : ∀ i, IInv inp z₁ i ((selfRounds T z₁ z₂).monitor M inp i).i ∧
      (((selfRounds T z₁ z₂).monitor M inp i).e = .off ∨ ∀ j < i, z₁ j = z₂ j) ∧
      AInv M inp z₁ z₂ i ((selfRounds T z₁ z₂).monitor M inp i).a := by
    intro i
    induction i with
    | zero => exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr fun j hj => absurd hj (by omega),
        Or.inr (Or.inl ⟨rfl, fun j hj => absurd hj (by omega)⟩)⟩
    | succ i ih =>
      exact ⟨(iStep_self hR z₁ i _ ih.1).1, (eStep_self T z₁ z₂ i _ ih.2.1).1,
        (aStep_self hR z₁ z₂ i _ ih.2.2).1⟩
  obtain ⟨hi, he, ha⟩ := hinv i
  rw [Rounds.flag_eq]
  have h1 := (iStep_self hR z₁ i _ hi).2
  have h2 := (eStep_self T z₁ z₂ i _ he).2
  have h3 := (aStep_self hR z₁ z₂ i _ ha).2
  simp only [selfRounds] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  rfl

/-- `Good` is the genuine response, for every memory type: forced response gives one
direction, and the self-quiet covering gives the other. -/
theorem good_iff_response {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem} :
    (hardOf M inp).Good T ↔ ∀ n, response T n = enc (run M inp n) :=
  ⟨fun h => forced_of_covers (covers_of_good h),
    fun h => good_of_covers (covers_of_selfQuiet (selfQuiet_of_response h))⟩

end Quiet

/-! ## The trace adapter and finite completion -/

section Trace

variable {Q : Type} [DecidableEq Q] [Inhabited Q] {Mem : Type}

/-- The memories of the trace adapter: a time up to `t`, and the waiting phase (`none`) or
an emission position up to `K` (`some k`: the next output is symbol `k + 1`). -/
abbrev TraceMem (t K : ℕ) : Type := Fin (t + 1) × Option (Fin (K + 1))

/-- The trace adapter. A waiting memory counts the waiting observations up to `t` and holds
at `t`. A trigger at time `n` gives the header of `run M inp n` and starts the emission. The
emission ignores the private value, gives symbol `k + 1` of the stream at position `k`, and
holds at position `K`. The outputs while waiting are blank pairs; no check of D reads the
guess of a lane before its first trigger. -/
def trace (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ) : Adapter Q (TraceMem t K) where
  init _ := (0, none)
  observe m _ := m
  choose m _ z :=
    match m, z with
    | (n, none), false => (.pair false false, (⟨min (n.val + 1) t, by omega⟩, none))
    | (n, none), true => (enc (run M inp n) 0, (n, some 0))
    | (n, some k), _ => (enc (run M inp n) (k.val + 1), (n, some ⟨min (k.val + 1) K, by omega⟩))
  receipt m _ := m

/-- The configurations up to time `t` are blank beyond distance `K`. -/
def TapeBound (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ) : Prop :=
  ∀ n ≤ t, ∀ k, K ≤ k → enc (run M inp n) (k + 1) = .pair false false

omit [DecidableEq Q] [Inhabited Q] in
/-- Each configuration is blank beyond some distance: a `ListBlank` is the class of a list. -/
theorem exists_blank (c : TM0.Cfg Bool Q) :
    ∃ K, ∀ k, K ≤ k → enc c (k + 1) = .pair false false := by
  obtain ⟨q, ⟨h, L, R⟩⟩ := c
  induction L using ListBlank.induction_on with
  | h l =>
    induction R using ListBlank.induction_on with
    | h r =>
      refine ⟨max l.length r.length, fun k hk => ?_⟩
      simp only [enc, ListBlank.nth_mk, Out.pair.injEq]
      exact ⟨List.getI_eq_default _ (by omega), List.getI_eq_default _ (by omega)⟩

omit [DecidableEq Q] in
/-- For each time `t`, some distance bounds the configurations up to time `t`. -/
theorem exists_tapeBound (M : TM0.Machine Bool Q) (inp : List Bool) (t : ℕ) :
    ∃ K, TapeBound M inp t K := by
  induction t with
  | zero =>
    obtain ⟨K, hK⟩ := exists_blank (run M inp 0)
    exact ⟨K, fun n hn k hk => by obtain rfl : n = 0 := by omega
                                  exact hK k hk⟩
  | succ t ih =>
    obtain ⟨K₀, hK₀⟩ := ih
    obtain ⟨K₁, hK₁⟩ := exists_blank (run M inp (t + 1))
    refine ⟨max K₀ K₁, fun n hn k hk => ?_⟩
    rcases Nat.lt_or_ge n (t + 1) with h | h
    · exact hK₀ n (by omega) k (by omega)
    · obtain rfl : n = t + 1 := by omega
      exact hK₁ k (by omega)

omit [DecidableEq Q] in
/-- After a halt at `t`, the configuration at time `n` is the one at `min n t`. -/
theorem run_min {M : TM0.Machine Bool Q} {inp : List Bool} {t : ℕ}
    (hh : (TM0.step M (run M inp t)).isNone = true) (n : ℕ) :
    run M inp (min n t) = run M inp n := by
  rcases le_total n t with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, show n = t + (n - t) by omega, run_add, iterate_of_halted hh]

omit [DecidableEq Q] in
/-- The waiting memory of the trace adapter after `n` waiting observations. -/
theorem memAt_trace (M : TM0.Machine Bool Q) (inp : List Bool) (t K n : ℕ) :
    memAt (trace M inp t K) n = (⟨min n t, by omega⟩, none) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [memAt, Function.iterate_succ_apply', ← memAt, ih]
    simp only [waitStep, trace, Prod.mk.injEq, and_true]
    ext
    simp only
    omega

omit [DecidableEq Q] in
/-- The emission of the trace adapter after `k` further observations. -/
theorem iterate_trace_emit (M : TM0.Machine Bool Q) (inp : List Bool) (t K : ℕ)
    (n : Fin (t + 1)) (j : ℕ) (hj : j ≤ K) (k : ℕ) :
    (waitStep (trace M inp t K))^[k] (n, some ⟨j, by omega⟩) =
      (n, some ⟨min (j + k) K, by omega⟩) := by
  induction k with
  | zero => simp [Nat.min_eq_left hj]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [waitStep, trace, Prod.mk.injEq, Option.some.injEq, true_and]
    ext
    simp only
    omega

omit [DecidableEq Q] in
/-- The trace adapter of a halt at `t` has the genuine responses, when `K` bounds the tapes
up to `t`. -/
theorem response_trace {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}
    (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K) (n : ℕ) :
    response (trace M inp t K) n = enc (run M inp n) := by
  funext k
  rw [response, memAt_trace]
  cases k with
  | zero =>
    show enc (run M inp (min n t)) 0 = _
    rw [run_min hh]
  | succ k =>
    show ((trace M inp t K).choose ((waitStep (trace M inp t K))^[k]
      (⟨min n t, by omega⟩, some ⟨0, by omega⟩)) () false).1 = _
    rw [iterate_trace_emit M inp t K _ 0 (Nat.zero_le _) k]
    show enc (run M inp (min n t)) (min (0 + k) K + 1) = _
    rw [run_min hh, Nat.zero_add]
    rcases le_total k K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, ← run_min hh, hK _ (Nat.min_le_right n t) K le_rfl,
        hK _ (Nat.min_le_right n t) k h]

/-- The trace adapter of a halt at `t` is good. -/
theorem good_trace {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}
    (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K) :
    (hardOf M inp).Good (trace M inp t K) :=
  good_iff_response.mpr (response_trace hh hK)

omit [DecidableEq Q] [Inhabited Q] in
/-- A renaming of the memories commutes with the waiting steps. -/
theorem iterate_waitStep_relabel {Mem' : Type} (T : Adapter Q Mem) (e : Mem ≃ Mem') (k : ℕ)
    (m : Mem) : (waitStep (T.relabel e))^[k] (e m) = e ((waitStep T)^[k] m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    simp [waitStep, Transducer.relabel]

omit [DecidableEq Q] [Inhabited Q] in
/-- A renaming of the memories keeps the responses. -/
theorem response_relabel {Mem' : Type} (T : Adapter Q Mem) (e : Mem ≃ Mem') (n : ℕ) :
    response (T.relabel e) n = response T n := by
  have hm : memAt (T.relabel e) n = e (memAt T n) := iterate_waitStep_relabel T e n _
  funext k
  rw [response, response, hm]
  cases k with
  | zero => simp [respondFrom, Transducer.relabel]
  | succ k =>
    simp only [respondFrom]
    rw [show ((T.relabel e).choose (e (memAt T n)) () true).2 =
      e (T.choose (memAt T n) () true).2 by simp [Transducer.relabel],
      iterate_waitStep_relabel]
    simp [Transducer.relabel]

/-- A renaming of the memories keeps `Good` for the hard instance. -/
theorem good_relabel {Mem' : Type} {M : TM0.Machine Bool Q} {inp : List Bool}
    {T : Adapter Q Mem} (hT : (hardOf M inp).Good T) (e : Mem ≃ Mem') :
    (hardOf M inp).Good (T.relabel e) :=
  good_iff_response.mpr fun n => (response_relabel T e n).trans (good_iff_response.mp hT n)

/-- `Instance.GoodRelabel` for the hard instance, with memories in `Type`: a renaming of the
memories keeps `Good`. -/
theorem hardOf_goodRelabel (M : TM0.Machine Bool Q) (inp : List Bool) :
    Instance.GoodRelabel.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} (hardOf M inp) :=
  fun _ _ _ e hT => good_relabel hT e

/-- With a halt at `t` and a bound `K` on the tapes up to time `t`, some good adapter has at
most `(t + 1) * (K + 2)` memories: the trace adapter, renamed onto `Fin`. The bound is not
least; `leastMemory` of `Minerva.Transition.AdapterLeast` gives the exact value. -/
theorem exactWithin_trace {M : TM0.Machine Bool Q} {inp : List Bool} {t K : ℕ}
    (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K) :
    (hardOf M inp).ExactWithin ((t + 1) * (K + 2)) := by
  refine ⟨Fintype.card (TraceMem t K), by simp, (trace M inp t K).relabel
    (Fintype.equivFin _), good_relabel (good_trace hh hK) _⟩

/-- Finite completion: a first halt gives a finite exact adapter. The witness is the trace
adapter with `(t + 1) * (K + 2)` memories, for some `K` that bounds the tapes up to time `t`.
Only the halt at `t` is used, not its minimality. -/
theorem haltingWitness (M : TM0.Machine Bool Q) (inp : List Bool) : HaltingWitness M inp :=
  fun t ht =>
    let ⟨_, hK⟩ := exists_tapeBound M inp t
    let ⟨_, _, T, hT⟩ := exactWithin_trace ht.1 hK
    ⟨_, T, hT⟩

omit [DecidableEq Q] in
/-- A finite check of the genuine response: the responses up to time `t` agree up to
position `K`, the waiting memory holds at `t`, and every emission reaches, after `K` waiting
steps, a memory `b` that outputs a blank pair and keeps itself. -/
theorem response_of_check {M : TM0.Machine Bool Q} {inp : List Bool} {T : Adapter Q Mem}
    {t K : ℕ} (hh : (TM0.step M (run M inp t)).isNone = true) (hK : TapeBound M inp t K)
    (hhold : waitStep T (memAt T t) = memAt T t) (b : Mem)
    (hb : T.choose b () false = (.pair false false, b))
    (htail : ∀ n ≤ t, (waitStep T)^[K] (T.choose (memAt T n) () true).2 = b)
    (hfin : ∀ n ≤ t, ∀ k ≤ K, response T n k = enc (run M inp n) k) (n : ℕ) :
    response T n = enc (run M inp n) := by
  have hmem : memAt T n = memAt T (min n t) := by
    rcases le_total n t with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, memAt, show n = (n - t) + t by omega, Function.iterate_add_apply,
        ← memAt, Function.iterate_fixed hhold]
  have hwb : waitStep T b = b := congrArg Prod.snd hb
  funext k
  rw [response, hmem, ← run_min hh n]
  rcases le_or_gt k K with hk | hk
  · exact hfin _ (Nat.min_le_right n t) k hk
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show (T.choose ((waitStep T)^[k'] (T.choose (memAt T (min n t)) () true).2) () false).1 = _
    rw [show k' = (k' - K) + K by omega, Function.iterate_add_apply,
      htail _ (Nat.min_le_right n t), Function.iterate_fixed hwb, hb,
      hK _ (Nat.min_le_right n t) _ (by omega)]

end Trace

/-- Finite completion for every machine and input: `HaltingWitnessAll`. -/
theorem haltingWitnessAll : HaltingWitnessAll :=
  fun _ _ _ M inp => haltingWitness M inp

/-- Theorem N over the generic model, proved as stated: for every source `U` with
`Universal U inputOf` and `ClockComputable U inputOf`, the hard family `hard U inputOf` has
no computable memory cutoff. Its content rests on `SourceExists`, one fixed machine with both
premises; `sourceExists` in `Minerva.Transition.AdapterSource` proves it. -/
theorem theoremN : TheoremN :=
  theoremN_of_witness haltingWitnessAll

/-! ## The fragment of the hard family -/

section Shape

/-- With a finite control type, the stream alphabet is finite. It has `2 * |Q| + 4`
symbols: `2 * |Q|` headers and 4 pairs. -/
instance Out.finite {Q : Type} [Finite Q] : Finite (Out Q) :=
  haveI := Fintype.ofFinite Q
  Finite.of_injective (fun o : Out Q => match o with
    | .header q h => ((some q, h, false) : Option Q × Bool × Bool)
    | .pair l r => (none, l, r))
    (by rintro (⟨q, h⟩ | ⟨l, r⟩) (⟨q', h'⟩ | ⟨l', r'⟩) hc <;> simp_all)

/-- The equal check has three states. -/
instance ESt.finite : Finite ESt :=
  Finite.of_injective (fun s : ESt => match s with
    | .pre => (0 : Fin 3)
    | .run => 1
    | .off => 2)
    (by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- With a finite control type, the successor check has finitely many states:
`2 * (2 * |Q| + 4) + 18 = 4 * |Q| + 26`. -/
instance ASt.finite {Q : Type} [Finite Q] : Finite (ASt Q) :=
  haveI := Fintype.ofFinite (Out Q)
  Finite.of_injective (fun s : ASt Q => match s with
    | .pre => ((0, none, false, false) : Fin 8 × Option (Out Q) × Bool × Bool)
    | .wait h => (1, some h, false, false)
    | .copy p => (2, some p, false, false)
    | .r1 x y => (3, none, x, y)
    | .r x y => (4, none, x, y)
    | .l1 x y => (5, none, x, y)
    | .l x y => (6, none, x, y)
    | .off => (7, none, false, false))
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- There are three lanes. -/
instance Lane.finite : Finite Lane :=
  Finite.of_injective (fun j : Lane => match j with
    | .dummy => (0 : Fin 3)
    | .one => 1
    | .two => 2)
    (by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- The position of the initial check is at most `n`. `ISt` is infinite, because `pos k`
holds any `k : ℕ`, so `DSt Q` is not a finite type, also for a finite `Q`. `iStep` caps the
position at its bound, and `dStep` gives the bound `inp.length + 1`. So the states of D are
finite only within this bound. -/
def ISt.Within (n : ℕ) : ISt → Prop
  | .pos k => k ≤ n
  | _ => True

/-- Every state of D in a state of H has its initial check within `n`. -/
def HSt.Within {Q : Type} (n : ℕ) : HSt Q → Prop
  | .await d => d.i.Within n
  | .pub d _ => d.i.Within n
  | _ => True

/-- Every state of D in a state of C has its initial check within `n`. -/
def CSt.Within {Q : Type} (n : ℕ) : CSt Q → Prop
  | .await _ d _ => d.i.Within n
  | .sel _ d _ _ _ _ => d.i.Within n
  | .pub _ d _ _ => d.i.Within n
  | _ => True

/-- The codes of the states of D within `n`: the initial check (the start, `off`, or a
position up to `n`), the equal check, and the successor check. With a finite control type,
there are `(n + 3) * 3 * (4 * |Q| + 26)` codes. -/
abbrev DCode (Q : Type) (n : ℕ) : Type := Option (Option (Fin (n + 1))) × ESt × ASt Q

/-- The state of D of a code. -/
def DSt.ofCode {Q : Type} (n : ℕ) (x : DCode Q n) : DSt Q :=
  ⟨match x.1 with
    | none => .start
    | some none => .off
    | some (some k) => .pos k, x.2.1, x.2.2⟩

/-- Each state of D within `n` has a code. -/
theorem DSt.exists_ofCode {Q : Type} {n : ℕ} {d : DSt Q} (h : d.i.Within n) :
    ∃ x, DSt.ofCode n x = d := by
  obtain ⟨i, e, a⟩ := d
  cases i with
  | start => exact ⟨(none, e, a), rfl⟩
  | pos k => exact ⟨(some (some ⟨k, Nat.lt_succ_of_le h⟩), e, a), rfl⟩
  | off => exact ⟨(some none, e, a), rfl⟩

/-- The states of H with every initial check within `n` form a finite set. Let `d` be the
number of codes in `DCode Q n`. The set has `3 * d + 4` elements: `d` Live states, `2 * d`
pending publications, and the four modes. -/
theorem HSt.finite_within {Q : Type} [Finite Q] (n : ℕ) : {s : HSt Q | s.Within n}.Finite := by
  haveI := Fintype.ofFinite ESt
  haveI := Fintype.ofFinite (ASt Q)
  refine (((Set.finite_range fun x : DCode Q n => HSt.await (DSt.ofCode n x)).union
    (Set.finite_range fun x : DCode Q n × Bool => HSt.pub (DSt.ofCode n x.1) x.2)).union
    (Set.toFinite {HSt.modeP, .modeF, .pubP, .pubF})).subset ?_
  intro s hs
  cases s with
  | await d =>
    obtain ⟨x, rfl⟩ := DSt.exists_ofCode hs
    exact Or.inl (Or.inl ⟨x, rfl⟩)
  | pub d bad =>
    obtain ⟨x, rfl⟩ := DSt.exists_ofCode hs
    exact Or.inl (Or.inr ⟨(x, bad), rfl⟩)
  | _ => simp

/-- The states of C with every initial check within `n` form a finite set. Let `d` be the
number of codes in `DCode Q n`. The set has `18 * d + 24 * d * (2 * |Q| + 4) + 5`
elements: `6 * d` Live states, `24 * d * (2 * |Q| + 4)` Choose states, `12 * d` pending
publications, the start, and the four modes. -/
theorem CSt.finite_within {Q : Type} [Finite Q] (n : ℕ) : {c : CSt Q | c.Within n}.Finite := by
  haveI := Fintype.ofFinite (Out Q)
  haveI := Fintype.ofFinite ESt
  haveI := Fintype.ofFinite (ASt Q)
  haveI := Fintype.ofFinite Lane
  refine ((((Set.finite_range fun x : Lane × DCode Q n × Bool =>
      CSt.await x.1 (DSt.ofCode n x.2.1) x.2.2).union
    (Set.finite_range fun x : Lane × DCode Q n × Bool × Bool × Bool × Out Q =>
      CSt.sel x.1 (DSt.ofCode n x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)).union
    (Set.finite_range fun x : Lane × DCode Q n × Bool × Bool =>
      CSt.pub x.1 (DSt.ofCode n x.2.1) x.2.2.1 x.2.2.2)).union
    (Set.toFinite {CSt.init, .modeP, .modeF, .pubP, .pubF})).subset ?_
  intro c hc
  cases c with
  | await j d e =>
    obtain ⟨x, rfl⟩ := DSt.exists_ofCode hc
    exact Or.inl (Or.inl (Or.inl ⟨(j, x, e), rfl⟩))
  | sel j d bad e z b =>
    obtain ⟨x, rfl⟩ := DSt.exists_ofCode hc
    exact Or.inl (Or.inl (Or.inr ⟨(j, x, bad, e, z, b), rfl⟩))
  | pub j d bad e =>
    obtain ⟨x, rfl⟩ := DSt.exists_ofCode hc
    exact Or.inl (Or.inr ⟨(j, x, bad, e), rfl⟩)
  | _ => simp

variable {Q : Type} [DecidableEq Q] [Inhabited Q]

omit [Inhabited Q] in
/-- One round of the initial check keeps its position within a bound `n ≥ 1`. -/
theorem iStep_within {c₀ : TM0.Cfg Bool Q} {n : ℕ} (hn : 1 ≤ n) {s : ISt} (hs : s.Within n)
    (a : Bool) (b : Out Q) : (iStep c₀ n s a b).1.Within n := by
  cases s <;> cases a <;> simp_all [iStep, ISt.Within]

/-- One round of D keeps the initial check within `inp.length + 1`. -/
theorem dStep_within {M : TM0.Machine Bool Q} {inp : List Bool} {d : DSt Q}
    (hd : d.i.Within (inp.length + 1)) (a₁ a₂ : Bool) (b₁ b₂ : Out Q) :
    (dStep M inp d a₁ a₂ b₁ b₂).1.i.Within (inp.length + 1) :=
  iStep_within (by omega) hd a₁ b₁

/-- A row of H keeps the initial check within `inp.length + 1`. -/
theorem hNext_within {M : TM0.Machine Bool Q} {inp : List Bool} {s s' : HSt Q} {a : Lt Q}
    (hs : s.Within (inp.length + 1)) (h : hNext M inp s a = some s') :
    s'.Within (inp.length + 1) := by
  cases s with
  | await d =>
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      simp only [hNext, Option.some.injEq] at h
      subst h
      exact dStep_within hs a₁ a₂ b₁ b₂
    | _ => simp [hNext] at h
  | pub d bad =>
    cases bad <;> cases a <;> simp [hNext] at h <;> subst h <;> trivial
  | _ =>
    cases a <;> simp [hNext] at h
    subst h
    trivial

/-- A Letter row of C keeps the initial check within `inp.length + 1`. -/
theorem cNext_within {M : TM0.Machine Bool Q} {inp : List Bool} {c c' : CSt Q} {a : Lt Q}
    (hc : c.Within (inp.length + 1)) (h : cNext M inp c a = some c') :
    c'.Within (inp.length + 1) := by
  cases c with
  | await j d e =>
    cases a with
    | data a₁ a₂ b₁ b₂ =>
      simp only [cNext, Option.some.injEq] at h
      subst h
      exact dStep_within hc a₁ a₂ b₁ b₂
    | _ => simp [cNext] at h
  | pub j d bad e =>
    cases bad
    · cases a <;> simp [cNext] at h
      subst h
      exact hc
    · simp only [cNext] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        split <;> trivial
      · simp at h
  | _ => cases a <;> simp [cNext] at h <;> subst h <;> trivial

/-- A row of C of any kind keeps the initial check within `inp.length + 1`. -/
theorem plantStep_within {M : TM0.Machine Bool Q} {inp : List Bool} {c c' : CSt Q}
    (hc : c.Within (inp.length + 1)) (h : (plant M inp).Step c c') :
    c'.Within (inp.length + 1) := by
  rcases h with ⟨a, ha⟩ | ⟨-, j, rfl⟩ | ⟨_, hd⟩ | ⟨_, _, _, u, ⟨j, d, bad, e, b, rfl, rfl⟩, rfl⟩ |
      ⟨_, hr⟩
  · exact cNext_within hc ha
  · trivial
  · exact hd.elim
  · exact hc
  · exact hr.elim

/-- A state of H that the anchor reaches has its initial check within `inp.length + 1`. -/
theorem reach_canonical_within {M : TM0.Machine Bool Q} {inp : List Bool} {w : List (Lt Q)}
    {s : HSt Q} (h : ((canonical M inp).system isInput).Reach anchor.canonical w s) :
    s.Within (inp.length + 1) := by
  induction h with
  | nil => trivial
  | silent _ hs _ => exact (hs : False).elim
  | letter _ hs ih => exact hNext_within ih hs

/-- A state of C that the start reaches by rows of any kind has its initial check within
`inp.length + 1`. -/
theorem reach_plant_within {M : TM0.Machine Bool Q} {inp : List Bool} {c : CSt Q}
    (h : Relation.ReflTransGen (plant M inp).Step .init c) : c.Within (inp.length + 1) := by
  induction h with
  | refl => trivial
  | tail _ hs ih => exact plantStep_within ih hs

/-- With a finite control type, H reaches finitely many states from the anchor. Each
reached state keeps its initial check within `inp.length + 1` (`reach_canonical_within`), so
the reached set is in the finite set of `HSt.finite_within`. -/
theorem finite_reach_canonical [Finite Q] (M : TM0.Machine Bool Q) (inp : List Bool) :
    {s | ∃ w, ((canonical M inp).system isInput).Reach anchor.canonical w s}.Finite :=
  (HSt.finite_within _).subset fun _ ⟨_, hw⟩ => reach_canonical_within hw

/-- With a finite control type, C reaches finitely many states from the start, by rows of
any kind and every Choose target. Each reached state keeps its initial check within
`inp.length + 1` (`reach_plant_within`), so the reached set is in the finite set of
`CSt.finite_within`. -/
theorem finite_reach_plant [Finite Q] (M : TM0.Machine Bool Q) (inp : List Bool) :
    {c | Relation.ReflTransGen (plant M inp).Step .init c}.Finite :=
  (CSt.finite_within _).subset fun _ hc => reach_plant_within hc

/-- `Finite Q` is necessary: when H reaches finitely many states from the anchor, the
control type is finite. A first DATA letter that triggers lane one with the guesses
`header q false` reaches a different state for each `q`, because the successor check
buffers the guess. -/
theorem finite_of_finite_reach_canonical {M : TM0.Machine Bool Q} {inp : List Bool}
    (h : {s | ∃ w, ((canonical M inp).system isInput).Reach anchor.canonical w s}.Finite) :
    Finite Q := by
  let f : Q → HSt Q := fun q =>
    .pub (dStep M inp DSt.init true false (.header q false) (.header q false)).1
      (dStep M inp DSt.init true false (.header q false) (.header q false)).2
  have hf : Function.Injective f := by
    intro q q' hq
    injection hq with hd
    have ha := congrArg DSt.a hd
    simp only [dStep, aStep, DSt.init, ASt.wait.injEq, Out.header.injEq, and_true] at ha
    exact ha
  have hmem : ∀ q, f q ∈
      {s | ∃ w, ((canonical M inp).system isInput).Reach anchor.canonical w s} := fun q =>
    ⟨[.data true false (.header q false) (.header q false)], .letter .nil rfl⟩
  haveI := h.to_subtype
  exact Finite.of_injective (Set.codRestrict f _ hmem) ((Set.injective_codRestrict hmem).mpr hf)

/-- H reaches finitely many states from the anchor exactly when the control type is
finite. -/
theorem finite_reach_canonical_iff {M : TM0.Machine Bool Q} {inp : List Bool} :
    {s | ∃ w, ((canonical M inp).system isInput).Reach anchor.canonical w s}.Finite ↔
      Finite Q :=
  ⟨finite_of_finite_reach_canonical, fun _ => finite_reach_canonical M inp⟩

/-- After a non-Letter row of C, no non-Letter row follows: the Silent rows leave the start,
the Choose rows leave a Choose state, and both enter a Live state or a pending publication. -/
theorem plant_nonLetter_nonLetter {M : TM0.Machine Bool Q} {inp : List Bool}
    {c c' c'' : CSt Q} (h : (plant M inp).NonLetter c c') : ¬ (plant M inp).NonLetter c' c'' := by
  rcases h with ⟨-, j, rfl⟩ | ⟨_, hd⟩ | ⟨_, _, _, u, ⟨j, d, bad, e, b, rfl, rfl⟩, rfl⟩ | ⟨_, hr⟩
  · rintro (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, h, -⟩, -⟩ | ⟨_, hr⟩)
    · cases h
    · exact hd
    · cases h
    · exact hr
  · exact hd.elim
  · rintro (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, _, _, ⟨_, _, _, _, _, h, -⟩, -⟩ | ⟨_, hr⟩)
    · cases h
    · exact hd
    · cases h
    · exact hr
  · exact hr.elim

/-- C has at most one microstep between two letters. -/
theorem plant_microstepsBounded (M : TM0.Machine Bool Q) (inp : List Bool) :
    (plant M inp).MicrostepsBounded 1 := fun f hf =>
  plant_nonLetter_nonLetter (hf 0 (by omega)) (hf 1 le_rfl)

/-- The bound 1 is sharp: the lane choice at the start is a microstep. -/
theorem plant_not_microstepsBounded_zero (M : TM0.Machine Bool Q) (inp : List Bool) :
    ¬ (plant M inp).MicrostepsBounded 0 := fun h =>
  h (fun i => if i = 0 then .init else .await .dummy DSt.init false) fun i hi => by
    obtain rfl : i = 0 := by omega
    exact Or.inl ⟨rfl, .dummy, rfl⟩

/-- Each Choose row of C is the only row of its state. -/
theorem plant_chooseAlone (M : TM0.Machine Bool Q) (inp : List Bool) :
    (plant M inp).ChooseAlone := by
  rintro c v z ts ⟨j, d, bad, e, b, rfl, rfl⟩
  refine ⟨fun a c' h => ?_, fun c' h => ?_, fun _ _ h => h, fun _ _ h => h, ?_⟩
  · have h' : cNext M inp (.sel j d bad e z b) a = some c' := h
    rw [cNext_sel] at h'
    cases h'
  · cases h.1
  · rintro v' z' ts' ⟨j', d', bad', e', b', h, rfl⟩
    cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The hard instance is in the fragment, with the microstep bound 1. -/
theorem hardOf_hardShape [Finite Q] (M : TM0.Machine Bool Q) (inp : List Bool) :
    HardShape (hardOf M inp) 1 where
  valid := hardOf_valid M inp
  lawful _ T := hardOf_lawful M inp T
  one_anchor := ⟨anchor, rfl⟩
  no_deliveries _ _ _ h := h
  no_receipts _ _ _ h := h
  choose_alone := plant_chooseAlone M inp
  microsteps := plant_microstepsBounded M inp
  finite_canonical a ha := by
    rw [show (hardOf M inp).anchors = {anchor} from rfl, Set.mem_singleton_iff] at ha
    subst ha
    exact finite_reach_canonical M inp
  finite_candidate a ha := by
    rw [show (hardOf M inp).anchors = {anchor} from rfl, Set.mem_singleton_iff] at ha
    subst ha
    exact finite_reach_plant M inp

/-- `HardInstanceShape` as stated, for every finite control type. -/
theorem hardInstanceShape [Finite Q] : HardInstanceShape (Q := Q) :=
  hardOf_hardShape

/-- Theorem N over the fragment. Let the control type be finite, and let a source satisfy
`Universal` and `ClockComputable`. Then no computable bound on a size suffices over the
class of instances with `HardShape` and the microstep bound 1. Hypothesis: the size is
computable along the hard family. Its content rests on a source with a finite control type;
`sourceExistsFinite` in `Minerva.Transition.AdapterSource` gives one. -/
theorem noComputableCutoffOn_hardShape [Finite Q] {U : TM0.Machine Bool Q}
    {inputOf : Nat.Partrec.Code → List Bool} (hU : Universal U inputOf)
    (hC : ClockComputable U inputOf)
    {size : Instance (HSt Q) (CSt Q) (Lt Q) Unit Unit Bool (Out Q) Unit Unit → ℕ}
    (hs : Computable fun c => size (hard U inputOf c)) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ SufficientCutoffOn {A | HardShape A 1} size B :=
  (theoremN Q U inputOf hU hC).on (fun c => hardOf_hardShape U (inputOf c)) hs

end Shape

end Minerva.Transition.Adapter.Hard

/-- info: 'Minerva.Transition.Adapter.Hard.CSt.toH' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.CSt.toH

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.verdict_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.verdict_cases

/-- info: 'Minerva.Transition.Adapter.Hard.hNext_toH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hNext_toH

/-- info: 'Minerva.Transition.Adapter.Hard.hRun_of_laneRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hRun_of_laneRun

/-- info: 'Minerva.Transition.Adapter.Hard.hNext_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hNext_exists

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf_valid

/-- info: 'Minerva.Transition.Adapter.Hard.quiescent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.quiescent_iff

/-- info: 'Minerva.Transition.Adapter.Hard.enables_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.enables_product_iff

/-- info: 'Minerva.Transition.Adapter.Hard.quiescent_of_enables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.quiescent_of_enables

/-- info: 'Minerva.Transition.Adapter.Hard.quiescent_of_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.quiescent_of_silent

/-- info: 'Minerva.Transition.Adapter.Hard.settle_of_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.settle_of_ne

/-- info: 'Minerva.Transition.Adapter.Hard.cNext_data_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cNext_data_iff

/-- info: 'Minerva.Transition.Adapter.Hard.product_exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.product_exists_step

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf_lawful

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf_markedLanguagesEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf_markedLanguagesEqual

/-- info: 'Minerva.Transition.Adapter.Hard.good_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.good_of_covers

/-- info: 'Minerva.Transition.Adapter.Hard.good_iff_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.good_iff_covers

/-- info: 'Minerva.Transition.Adapter.Hard.SelfQuiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.SelfQuiet

/-- info: 'Minerva.Transition.Adapter.Hard.Rounds.lastFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Rounds.lastFlag

/-- info: 'Minerva.Transition.Adapter.Hard.selfQuiet_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.selfQuiet_of_covers

/-- info: 'Minerva.Transition.Adapter.Hard.live_or_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.live_or_split

/-- info: 'Minerva.Transition.Adapter.Hard.laneRun_of_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.laneRun_of_live

/-- info: 'Minerva.Transition.Adapter.Hard.foldlM_mode_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.foldlM_mode_isSome

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.values_data' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.values_data

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.values_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.values_other

/-- info: 'Minerva.Transition.Adapter.Hard.monitorOf_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitorOf_of_flags

/-- info: 'Minerva.Transition.Adapter.Hard.monitor_false_of_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.monitor_false_of_flags

/-- info: 'Minerva.Transition.Adapter.Hard.covers_of_selfQuiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.covers_of_selfQuiet

/-- info: 'Minerva.Transition.Adapter.Hard.memSeq_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memSeq_congr

/-- info: 'Minerva.Transition.Adapter.Hard.outSeq_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.outSeq_congr

/-- info: 'Minerva.Transition.Adapter.Hard.outSeq_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.outSeq_window

/-- info: 'Minerva.Transition.Adapter.Hard.forall_lt_succ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.forall_lt_succ

/-- info: 'Minerva.Transition.Adapter.Hard.triggerAt_of_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.triggerAt_of_ne

/-- info: 'Minerva.Transition.Adapter.Hard.triggerAt_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.triggerAt_self

/-- info: 'Minerva.Transition.Adapter.Hard.IInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.IInv

/-- info: 'Minerva.Transition.Adapter.Hard.iStep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iStep_self

/-- info: 'Minerva.Transition.Adapter.Hard.eStep_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eStep_self

/-- info: 'Minerva.Transition.Adapter.Hard.AInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.AInv

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_off' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_off

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_wait_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_wait_other

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_aInv_trigger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_aInv_trigger

/-- info: 'Minerva.Transition.Adapter.Hard.aStep_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.aStep_self

/-- info: 'Minerva.Transition.Adapter.Hard.selfQuiet_of_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.selfQuiet_of_response

/-- info: 'Minerva.Transition.Adapter.Hard.good_iff_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.good_iff_response

/-- info: 'Minerva.Transition.Adapter.Hard.TraceMem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.TraceMem

/-- info: 'Minerva.Transition.Adapter.Hard.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.trace

/-- info: 'Minerva.Transition.Adapter.Hard.TapeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.TapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.exists_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.exists_blank

/-- info: 'Minerva.Transition.Adapter.Hard.exists_tapeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.exists_tapeBound

/-- info: 'Minerva.Transition.Adapter.Hard.run_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.run_min

/-- info: 'Minerva.Transition.Adapter.Hard.memAt_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.memAt_trace

/-- info: 'Minerva.Transition.Adapter.Hard.iterate_trace_emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iterate_trace_emit

/-- info: 'Minerva.Transition.Adapter.Hard.response_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.response_trace

/-- info: 'Minerva.Transition.Adapter.Hard.good_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.good_trace

/-- info: 'Minerva.Transition.Adapter.Hard.iterate_waitStep_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iterate_waitStep_relabel

/-- info: 'Minerva.Transition.Adapter.Hard.response_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.response_relabel

/-- info: 'Minerva.Transition.Adapter.Hard.good_relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.good_relabel

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf_goodRelabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf_goodRelabel

/-- info: 'Minerva.Transition.Adapter.Hard.exactWithin_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.exactWithin_trace

/-- info: 'Minerva.Transition.Adapter.Hard.haltingWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.haltingWitness

/-- info: 'Minerva.Transition.Adapter.Hard.response_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.response_of_check

/-- info: 'Minerva.Transition.Adapter.Hard.haltingWitnessAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.haltingWitnessAll

/-- info: 'Minerva.Transition.Adapter.Hard.theoremN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.theoremN

/-- info: 'Minerva.Transition.Adapter.Hard.Out.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Out.finite

/-- info: 'Minerva.Transition.Adapter.Hard.ESt.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ESt.finite

/-- info: 'Minerva.Transition.Adapter.Hard.ASt.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ASt.finite

/-- info: 'Minerva.Transition.Adapter.Hard.Lane.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Lane.finite

/-- info: 'Minerva.Transition.Adapter.Hard.ISt.Within' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.ISt.Within

/-- info: 'Minerva.Transition.Adapter.Hard.HSt.Within' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HSt.Within

/-- info: 'Minerva.Transition.Adapter.Hard.CSt.Within' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.CSt.Within

/-- info: 'Minerva.Transition.Adapter.Hard.DCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.DCode

/-- info: 'Minerva.Transition.Adapter.Hard.DSt.ofCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.DSt.ofCode

/-- info: 'Minerva.Transition.Adapter.Hard.DSt.exists_ofCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.DSt.exists_ofCode

/-- info: 'Minerva.Transition.Adapter.Hard.HSt.finite_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.HSt.finite_within

/-- info: 'Minerva.Transition.Adapter.Hard.CSt.finite_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.CSt.finite_within

/-- info: 'Minerva.Transition.Adapter.Hard.iStep_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.iStep_within

/-- info: 'Minerva.Transition.Adapter.Hard.dStep_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.dStep_within

/-- info: 'Minerva.Transition.Adapter.Hard.hNext_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hNext_within

/-- info: 'Minerva.Transition.Adapter.Hard.cNext_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.cNext_within

/-- info: 'Minerva.Transition.Adapter.Hard.plantStep_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plantStep_within

/-- info: 'Minerva.Transition.Adapter.Hard.reach_canonical_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reach_canonical_within

/-- info: 'Minerva.Transition.Adapter.Hard.reach_plant_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reach_plant_within

/-- info: 'Minerva.Transition.Adapter.Hard.finite_reach_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.finite_reach_canonical

/-- info: 'Minerva.Transition.Adapter.Hard.finite_reach_plant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.finite_reach_plant

/-- info: 'Minerva.Transition.Adapter.Hard.finite_of_finite_reach_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.finite_of_finite_reach_canonical

/-- info: 'Minerva.Transition.Adapter.Hard.finite_reach_canonical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.finite_reach_canonical_iff

/-- info: 'Minerva.Transition.Adapter.Hard.plant_nonLetter_nonLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plant_nonLetter_nonLetter

/-- info: 'Minerva.Transition.Adapter.Hard.plant_microstepsBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plant_microstepsBounded

/-- info: 'Minerva.Transition.Adapter.Hard.plant_not_microstepsBounded_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plant_not_microstepsBounded_zero

/-- info: 'Minerva.Transition.Adapter.Hard.plant_chooseAlone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.plant_chooseAlone

/-- info: 'Minerva.Transition.Adapter.Hard.hardOf_hardShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardOf_hardShape

/-- info: 'Minerva.Transition.Adapter.Hard.hardInstanceShape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.hardInstanceShape

/-- info: 'Minerva.Transition.Adapter.Hard.noComputableCutoffOn_hardShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.noComputableCutoffOn_hardShape

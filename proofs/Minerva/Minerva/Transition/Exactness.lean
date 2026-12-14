import Minerva.Transition.OpenLanguage

set_option autoImplicit false

/-!
# Exactness under external contexts: Theorem V

A `Context` over a common monitor `legal` reads the retained word and calls one input.
`Compatible` is the common compatibility predicate: each input letter of a word is the
call of the context at its position and is legal there. It reads only the word, so one
predicate filters both systems.

A finite outcome under a context is a compatible word with a terminal state and its mark,
or with a stuck state and no mark. An infinite outcome is an infinite retained word with
all finite prefixes compatible. `Exact` compares both outcome sets under every context.

`exact_iff` is Theorem V: for two well-formed systems with one input predicate, exactness
holds if and only if the open languages and the marked languages agree. Sufficiency uses
that no reached state is stuck and Koenig's lemma (`runs_of_open`). Necessity uses the
context `Context.follow`, which calls the letters of one distinguishing word; it needs a
nonempty alphabet and the unbounded class of contexts.

## Masked and per-class forms

`Adm` is the legal-word mask: each input letter of a word is legal at its position.
A word is compatible with a context if and only if it is in `Adm` and each input letter
is the call of the context (`compatible_iff`). `System.Sound` holds the premises of
`WellFormed` without `InputsAtCuts`. `ExactOn K` compares the outcomes under the contexts
in `K` only. `Compatibles input K` holds for the words that are compatible with some
context in `K`.

`exact_on_iff` is the per-class form: for two sound systems with one input predicate,
`ExactOn K` holds if and only if the open and the marked languages agree on
`Compatibles input K`. It needs no `InputsAtCuts` and no nonempty alphabet. Over a
nonempty alphabet, the words compatible with some context are the `Adm` words
(`compatibles_univ`), and `exact_iff_masked` states `Exact` as language equality on
`Adm`. `InputsAtCuts` serves only to lift equality on `Adm` to equality on all words:
each reached word of a side with cuts is in `Adm` (`adm_of_reach`).
-/

namespace Minerva.Transition.OpenLanguage.System

universe u v w

variable {S : Type u} {A : Type v} {M : Type w} (X : System S A M)

/-- The premises of `WellFormed` without `InputsAtCuts`, at every reached state:
receptiveness against a common monitor, silent progress, finite branching, and a mark at
each terminal state. -/
structure Sound (legal : List A → A → Prop) (st : S) : Prop where
  receptive : X.Receptive legal st
  progress : X.SilentProgress st
  branching : X.FiniteBranching st
  marked : X.MarkedTerminals st

variable {X}

/-- A well-formed side is sound. -/
theorem WellFormed.sound {legal : List A → A → Prop} {st : S} (h : X.WellFormed legal st) :
    X.Sound legal st :=
  ⟨h.receptive, h.progress, h.branching, h.marked⟩

end Minerva.Transition.OpenLanguage.System

namespace Minerva.Transition.Exactness

open MinervaOrder.Spine OpenLanguage

universe u v w x

variable {A : Type v}

/-- An external context over the monitor `legal`. It reads the retained word only. When
some letter is legal after a word, the called letter is legal. -/
structure Context (legal : List A → A → Prop) where
  choose : List A → A
  total : ∀ w, (∃ x, legal w x) → legal w (choose w)

variable {legal : List A → A → Prop}

/-- Each input letter of `w` is the call of `κ` at its position and is legal there. -/
def Compatible (input : A → Prop) (κ : Context legal) (w : List A) : Prop :=
  ∀ i (h : i < w.length), input w[i] → w[i] = κ.choose (w.take i) ∧ legal (w.take i) w[i]

/-- The legal-word mask: each input letter of `w` is legal at its position. -/
def Adm (input : A → Prop) (legal : List A → A → Prop) (w : List A) : Prop :=
  ∀ i (h : i < w.length), input w[i] → legal (w.take i) w[i]

/-- The mask of a class `K` of contexts: `w` is compatible with some context in `K`. -/
def Compatibles (input : A → Prop) (K : Set (Context legal)) (w : List A) : Prop :=
  ∃ κ ∈ K, Compatible input κ w

/-- A word is compatible with `κ` if and only if it is in `Adm` and each input letter is
the call of `κ` at its position. -/
theorem compatible_iff {input : A → Prop} {κ : Context legal} {w : List A} :
    Compatible input κ w ↔ Adm input legal w ∧
      ∀ i (h : i < w.length), input w[i] → w[i] = κ.choose (w.take i) :=
  ⟨fun h => ⟨fun i hi ha => (h i hi ha).2, fun i hi ha => (h i hi ha).1⟩,
    fun h i hi ha => ⟨h.2 i hi ha, h.1 i hi ha⟩⟩

/-- A compatible word is in `Adm`. -/
theorem Adm.of_compatible {input : A → Prop} {κ : Context legal} {w : List A}
    (h : Compatible input κ w) : Adm input legal w :=
  (compatible_iff.mp h).1

/-- `Adm` reads the input predicate only through its extension. -/
theorem adm_congr {input input' : A → Prop} (hin : ∀ a, input a ↔ input' a) {w : List A} :
    Adm input legal w ↔ Adm input' legal w :=
  ⟨fun h i hi ha => h i hi ((hin _).mpr ha), fun h i hi ha => h i hi ((hin _).mp ha)⟩

open Classical in
/-- The context that calls the next letter of `w` when that letter is legal, and otherwise
some legal letter. -/
noncomputable def Context.follow [Nonempty A] (legal : List A → A → Prop) (w : List A) :
    Context legal where
  choose v :=
    if legal v (w.getD v.length (Classical.arbitrary A)) then
      w.getD v.length (Classical.arbitrary A)
    else if h : ∃ x, legal v x then h.choose else Classical.arbitrary A
  total v hv := by
    by_cases h : legal v (w.getD v.length (Classical.arbitrary A))
    · rw [if_pos h]
      exact h
    · rw [if_neg h, dif_pos hv]
      exact hv.choose_spec

/-- A word in `Adm` is compatible with the context that follows it. -/
theorem compatible_follow [Nonempty A] {input : A → Prop} {w : List A}
    (hw : Adm input legal w) : Compatible input (Context.follow legal w) w := by
  classical
  intro i hi ha
  have hl := hw i hi ha
  have hlen : (w.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hget : w.getD (w.take i).length (Classical.arbitrary A) = w[i] := by
    rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨?_, hl⟩
  show w[i] = (if legal (w.take i) (w.getD (w.take i).length (Classical.arbitrary A)) then
      w.getD (w.take i).length (Classical.arbitrary A)
    else if h : ∃ x, legal (w.take i) x then h.choose else Classical.arbitrary A)
  rw [hget, if_pos hl]

/-- Over a nonempty alphabet, the mask of the class of all contexts is `Adm`. -/
theorem compatibles_univ [Nonempty A] {input : A → Prop} {w : List A} :
    Compatibles input (Set.univ : Set (Context legal)) w ↔ Adm input legal w :=
  ⟨fun ⟨_, _, h⟩ => Adm.of_compatible h, fun h => ⟨_, Set.mem_univ _, compatible_follow h⟩⟩

theorem compatible_congr {input input' : A → Prop} (hin : ∀ a, input a ↔ input' a)
    {κ : Context legal} {w : List A} : Compatible input κ w ↔ Compatible input' κ w :=
  ⟨fun h i hi ha => h i hi ((hin _).mpr ha), fun h i hi ha => h i hi ((hin _).mp ha)⟩

theorem Compatible.of_prefix {input : A → Prop} {κ : Context legal} {w v : List A}
    (h : Compatible input κ v) (hwv : w <+: v) : Compatible input κ w := by
  intro i hi ha
  have hv : i < v.length := lt_of_lt_of_le hi hwv.length_le
  have he : w[i] = v[i] := hwv.getElem hi
  have ht : w.take i = v.take i := by
    obtain ⟨t, rfl⟩ := hwv
    exact (List.take_append_of_le_length (Nat.le_of_lt hi)).symm
  rw [he] at ha ⊢
  rw [ht]
  exact h i hv ha

theorem Compatible.snoc {input : A → Prop} {κ : Context legal} {w : List A} {a : A}
    (h : Compatible input κ w) (ha : input a → a = κ.choose w ∧ legal w a) :
    Compatible input κ (w ++ [a]) := by
  intro i hi hin
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i w.length with hlt | hge
  · have he : (w ++ [a])[i] = w[i] := List.getElem_append_left hlt
    have ht : (w ++ [a]).take i = w.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
    rw [he] at hin ⊢
    rw [ht]
    exact h i hlt hin
  · obtain rfl : i = w.length := by omega
    have he : (w ++ [a])[w.length] = a := by simp
    have ht : (w ++ [a]).take w.length = w := by simp
    rw [he] at hin ⊢
    rw [ht]
    exact ha hin

variable {S : Type u} {S' : Type w} {M : Type x}

/-- Under `κ`, the run stops at `p` after `w` without a mark: `p` is quiescent and not
terminal, enables no observed letter, and does not enable the legal call of `κ`. -/
def Stuck (X : System S A M) (κ : Context legal) (w : List A) (p : S) : Prop :=
  X.Quiescent p ∧ ¬ X.lts.Terminal p ∧ (∀ a, ¬ X.input a → ¬ X.Enables p a) ∧
    ¬ (legal w (κ.choose w) ∧ X.Enables p (κ.choose w))

/-- A finite outcome under `κ`: a compatible word `w` and a reached state that is terminal
with mark `o`, or stuck with `o = none`. -/
def FiniteOutcome (κ : Context legal) (X : System S A M) (st : S) (w : List A)
    (o : Option M) : Prop :=
  Compatible X.input κ w ∧ ∃ p, X.Reach st w p ∧
    ((X.lts.Terminal p ∧ o = X.mark p) ∨ (Stuck X κ w p ∧ o = none))

/-- An infinite outcome under `κ`: an infinite retained word of a run from `st` with every
finite prefix compatible. -/
def InfiniteOutcome (κ : Context legal) (X : System S A M) (st : S) (ω : ℕ → A) : Prop :=
  X.Runs st ω ∧ ∀ k, Compatible X.input κ ((List.range k).map ω)

/-- Under every context over `legal`, the two anchored systems have the same finite and the
same infinite outcomes. -/
def Exact (legal : List A → A → Prop) (X : System S A M) (st : S) (Y : System S' A M)
    (st' : S') : Prop :=
  ∀ κ : Context legal, (∀ w o, FiniteOutcome κ X st w o ↔ FiniteOutcome κ Y st' w o) ∧
    ∀ ω, InfiniteOutcome κ X st ω ↔ InfiniteOutcome κ Y st' ω

/-- Under every context in the class `K`, the two anchored systems have the same finite
and the same infinite outcomes. -/
def ExactOn (K : Set (Context legal)) (X : System S A M) (st : S) (Y : System S' A M)
    (st' : S') : Prop :=
  ∀ κ ∈ K, (∀ w o, FiniteOutcome κ X st w o ↔ FiniteOutcome κ Y st' w o) ∧
    ∀ ω, InfiniteOutcome κ X st ω ↔ InfiniteOutcome κ Y st' ω

/-- The two anchored systems admit the same words in `P`. -/
def OpenEqualOn (P : List A → Prop) (X : System S A M) (st : S) (Y : System S' A M)
    (st' : S') : Prop :=
  ∀ w, P w → (X.Open st w ↔ Y.Open st' w)

/-- For each mark, the two anchored systems have the same endpoint words in `P`. -/
def MarkedEqualOn (P : List A → Prop) (X : System S A M) (st : S) (Y : System S' A M)
    (st' : S') : Prop :=
  ∀ w m, P w → (X.Marked st w m ↔ Y.Marked st' w m)

/-- `Exact` is `ExactOn` the class of all contexts. -/
theorem exact_iff_exactOn_univ {X : System S A M} {st : S} {Y : System S' A M} {st' : S'} :
    Exact legal X st Y st' ↔ ExactOn (Set.univ : Set (Context legal)) X st Y st' :=
  ⟨fun h κ _ => h κ, fun h κ => h κ (Set.mem_univ κ)⟩

/-! ## One side -/

section Side

variable {X : System S A M} {st : S}

/-- A reached word is in `Adm` when the side is receptive and has inputs only at
quiescent states. Every use of `InputsAtCuts` in this leaf goes through this lemma. -/
theorem adm_of_reach (hr : X.Receptive legal st) (hc : X.InputsAtCuts st) {w : List A}
    {p : S} (h : X.Reach st w p) : Adm X.input legal w := by
  intro i hi ha
  have hsplit : w = (w.take i ++ [w[i]]) ++ w.drop (i + 1) := by
    rw [List.take_append_getElem hi, List.take_append_drop]
  rw [hsplit] at h
  obtain ⟨q, hq, -⟩ := h.split
  obtain ⟨p', hp', hen⟩ := hq.last
  exact (hr _ p' hp' (hc _ p' hp' _ ha hen) _).mpr ⟨ha, hen⟩

/-- An input letter of a reached word is legal at its position. -/
theorem legal_of_reach (hX : X.WellFormed legal st) {w : List A} {p : S}
    (hw : X.Reach st w p) {i : ℕ} (hi : i < w.length) (ha : X.input w[i]) :
    legal (w.take i) w[i] :=
  adm_of_reach hX.receptive hX.cuts hw i hi ha

/-- No reached state of a receptive side is stuck: a quiescent state that is not terminal
enables a letter, and an enabled input makes the call of the context legal and enabled. -/
theorem not_stuck (hr : X.Receptive legal st) (κ : Context legal) {w : List A} {p : S}
    (hw : X.Reach st w p) : ¬ Stuck X κ w p := by
  rintro ⟨hq, ht, hobs, hcall⟩
  obtain ⟨l, q', hs⟩ : ∃ l q', X.lts.step p l q' := by
    simpa [LTS.Terminal] using ht
  cases l with
  | none => exact hq q' hs
  | some a =>
    have ha : X.input a := by
      by_contra h
      exact hobs a h ⟨q', hs⟩
    have hk := κ.total w ⟨a, (hr w p hw hq a).mpr ⟨ha, q', hs⟩⟩
    exact hcall ⟨hk, ((hr w p hw hq _).mp hk).2⟩

/-- On a receptive side, a compatible reached state that is not terminal has a step that
keeps compatibility. -/
theorem successor (hr : X.Receptive legal st) {κ : Context legal} {v : List A} {q : S}
    (hv : X.Reach st v q) (hc : Compatible X.input κ v) (ht : ¬ X.lts.Terminal q) :
    ∃ l q', X.lts.step q l q' ∧ Compatible X.input κ (v ++ l.toList) := by
  classical
  by_cases hq : X.Quiescent q
  · obtain ⟨l, q', hs⟩ : ∃ l q', X.lts.step q l q' := by
      simpa [LTS.Terminal] using ht
    cases l with
    | none => exact absurd hs (hq q')
    | some a =>
      by_cases hb : ∃ b, ¬ X.input b ∧ X.Enables q b
      · obtain ⟨b, hb, q'', hs'⟩ := hb
        exact ⟨some b, q'', hs', hc.snoc fun h => absurd h hb⟩
      · have ha : X.input a := by
          by_contra h
          exact hb ⟨a, h, q', hs⟩
        have hk := κ.total v ⟨a, (hr v q hv hq a).mpr ⟨ha, q', hs⟩⟩
        obtain ⟨-, q'', hs''⟩ := (hr v q hv hq _).mp hk
        exact ⟨some (κ.choose v), q'', hs'', hc.snoc fun _ => ⟨rfl, hk⟩⟩
  · simp only [System.Quiescent, not_forall, not_not] at hq
    obtain ⟨q', hs⟩ := hq
    exact ⟨none, q', hs, by simpa using hc⟩

/-- On a receptive side with silent progress, a compatible reached word extends to a
complete outcome under the same context: a finite outcome on an extension, or an infinite
outcome through the word. -/
theorem extend (hr : X.Receptive legal st) (hprog : X.SilentProgress st) (κ : Context legal)
    {w : List A} {p : S} (hw : X.Reach st w p) (hc : Compatible X.input κ w) :
    (∃ v o, w <+: v ∧ FiniteOutcome κ X st v o) ∨
      ∃ ω, (List.range w.length).map ω = w ∧ InfiniteOutcome κ X st ω := by
  classical
  by_cases hfin : ∃ v q, w <+: v ∧ X.Reach st v q ∧ Compatible X.input κ v ∧
      X.lts.Terminal q
  · obtain ⟨v, q, hwv, hq, hcv, ht⟩ := hfin
    exact Or.inl ⟨v, X.mark q, hwv, hcv, q, hq, Or.inl ⟨ht, rfl⟩⟩
  right
  simp only [not_exists, not_and] at hfin
  let Node := {c : List A × S // w <+: c.1 ∧ X.Reach st c.1 c.2 ∧ Compatible X.input κ c.1}
  have child : ∀ c : Node, ∃ (l : Option A) (c' : Node),
      X.lts.step c.1.2 l c'.1.2 ∧ c'.1.1 = c.1.1 ++ l.toList := by
    rintro ⟨⟨v, q⟩, hwv, hq, hcv⟩
    obtain ⟨l, q', hs, hc'⟩ := successor hr hq hcv (hfin v q hwv hq hcv)
    refine ⟨l, ⟨⟨v ++ l.toList, q'⟩, hwv.trans (List.prefix_append _ _), ?_, hc'⟩, hs, rfl⟩
    cases l with
    | none => simpa using System.Reach.silent hq hs
    | some a => exact System.Reach.letter hq hs
  choose lab nxt hstep hword using child
  let start : Node := ⟨⟨w, p⟩, List.prefix_refl w, hw, hc⟩
  let node : ℕ → Node := fun n => nxt^[n] start
  have hnode : ∀ n, node (n + 1) = nxt (node n) := fun n =>
    Function.iterate_succ_apply' nxt n start
  let state : ℕ → S := fun n => (node n).1.2
  let label : ℕ → Option A := fun n => lab (node n)
  have step : ∀ n, X.lts.step (state n) (label n) (state (n + 1)) := by
    intro n
    simp only [state, label, hnode]
    exact hstep (node n)
  have hret : ∀ n, (node n).1.1 = w ++ Retained label n := by
    intro n
    induction n with
    | zero =>
      rw [retained_zero, List.append_nil]
      rfl
    | succ n ih =>
      rw [hnode, hword, ih, retained_succ, List.append_assoc]
  have hunb := System.retained_unbounded step fun n => hprog _ _ (node n).2.2.1
  obtain ⟨ω₀, hpre⟩ := exists_prefix_word hunb
  have hrun : X.Runs p ω₀ :=
    System.runs_of_stream state label rfl step (realizes_of_prefix hpre hunb)
  refine ⟨prepend w ω₀, ?_, hrun.of_reach hw, fun k => ?_⟩
  · rw [prepend_take w ω₀ le_rfl, List.take_length]
  · rcases le_or_gt k w.length with hk | hk
    · rw [prepend_take w ω₀ hk]
      exact hc.of_prefix (List.take_prefix k w)
    · obtain ⟨m, rfl⟩ : ∃ m, k = w.length + m := ⟨k - w.length, by omega⟩
      rw [prepend_range]
      obtain ⟨n, hn⟩ := realizes_of_prefix hpre hunb m
      rw [← hn, ← hret]
      exact (node n).2.2.2

end Side

/-! ## Theorem V -/

section Pair

variable {X : System S A M} {Y : System S' A M} {st : S} {st' : S'}

/-- Under `κ`, a finite outcome transfers along marked-language inclusion on the words
compatible with `κ`. The source side is receptive and marks its terminal states. -/
theorem finite_transfer {κ : Context legal} (hr : X.Receptive legal st)
    (hmk : X.MarkedTerminals st) (hin : ∀ a, X.input a ↔ Y.input a)
    (hm : ∀ w m, Compatible X.input κ w → X.Marked st w m → Y.Marked st' w m)
    {w : List A} {o : Option M} (h : FiniteOutcome κ X st w o) :
    FiniteOutcome κ Y st' w o := by
  obtain ⟨hc, p, hp, ⟨ht, rfl⟩ | ⟨hs, -⟩⟩ := h
  · obtain ⟨m, hk⟩ := Option.isSome_iff_exists.mp (hmk w p hp ht)
    obtain ⟨q, hq, ht', hk'⟩ := hm w m hc ⟨p, hp, ht, hk⟩
    exact ⟨(compatible_congr hin).mp hc, q, hq, Or.inl ⟨ht', by rw [hk, hk']⟩⟩
  · exact absurd hs (not_stuck hr κ hp)

/-- Under `κ`, an infinite outcome transfers along open-language inclusion on the words
compatible with `κ`. The target side branches finitely and has silent progress (Koenig's
lemma). -/
theorem infinite_transfer {κ : Context legal} (hb : Y.FiniteBranching st')
    (hprog : Y.SilentProgress st') (hin : ∀ a, X.input a ↔ Y.input a)
    (ho : ∀ w, Compatible X.input κ w → X.Open st w → Y.Open st' w) {ω : ℕ → A}
    (h : InfiniteOutcome κ X st ω) : InfiniteOutcome κ Y st' ω :=
  ⟨System.runs_of_open hb hprog fun k => ho _ (h.2 k) (h.1.open k),
    fun k => (compatible_congr hin).mp (h.2 k)⟩

/-- Under `κ`, a compatible open word of a receptive side with silent progress is open on
any side with at least its outcomes under `κ`. -/
theorem open_of_outcomes (hr : X.Receptive legal st) (hprog : X.SilentProgress st)
    {κ : Context legal}
    (hf : ∀ w o, FiniteOutcome κ X st w o → FiniteOutcome κ Y st' w o)
    (hi : ∀ ω, InfiniteOutcome κ X st ω → InfiniteOutcome κ Y st' ω)
    {w : List A} (hc : Compatible X.input κ w) (h : X.Open st w) : Y.Open st' w := by
  obtain ⟨p, hp⟩ := h
  rcases extend hr hprog κ hp hc with ⟨v, o, hwv, hv⟩ | ⟨ω, hω, hinf⟩
  · obtain ⟨-, q, hq, -⟩ := hf v o hv
    exact System.Open.of_prefix hwv ⟨q, hq⟩
  · have hopen := (hi ω hinf).1.open w.length
    rwa [hω] at hopen

/-- Under `κ`, a compatible marked word is marked on any side with at least its finite
outcomes under `κ`. No premise on either side is needed. -/
theorem marked_of_outcomes {κ : Context legal}
    (hf : ∀ w o, FiniteOutcome κ X st w o → FiniteOutcome κ Y st' w o)
    {w : List A} {m : M} (hc : Compatible X.input κ w) (h : X.Marked st w m) :
    Y.Marked st' w m := by
  obtain ⟨p, hp, ht, hmk⟩ := h
  obtain ⟨-, q, hq, ⟨ht', ho⟩ | ⟨-, ho⟩⟩ := hf w (some m) ⟨hc, p, hp, Or.inl ⟨ht, hmk.symm⟩⟩
  · exact ⟨q, hq, ht', ho.symm⟩
  · exact absurd ho (Option.some_ne_none m)

/-- Exactness on a class `K` of contexts. For two sound systems with one input predicate,
`ExactOn K` holds if and only if the open and the marked languages agree on the words
compatible with some context in `K`. It needs no `InputsAtCuts` and no nonempty alphabet.
Necessity uses the context in `K` that makes the word compatible; sufficiency transfers
the outcomes under each context in `K`. -/
theorem exact_on_iff {K : Set (Context legal)} (hX : X.Sound legal st)
    (hY : Y.Sound legal st') (hin : ∀ a, X.input a ↔ Y.input a) :
    ExactOn K X st Y st' ↔ OpenEqualOn (Compatibles X.input K) X st Y st' ∧
      MarkedEqualOn (Compatibles X.input K) X st Y st' := by
  have hin' : ∀ a, Y.input a ↔ X.input a := fun a => (hin a).symm
  constructor
  · intro h
    refine ⟨fun w ⟨κ, hκ, hc⟩ => ⟨?_, ?_⟩, fun w m ⟨κ, hκ, hc⟩ => ⟨?_, ?_⟩⟩
    · exact open_of_outcomes hX.receptive hX.progress (fun v o => ((h κ hκ).1 v o).mp)
        (fun ω => ((h κ hκ).2 ω).mp) hc
    · exact open_of_outcomes hY.receptive hY.progress (fun v o => ((h κ hκ).1 v o).mpr)
        (fun ω => ((h κ hκ).2 ω).mpr) ((compatible_congr hin).mp hc)
    · exact marked_of_outcomes (fun v o => ((h κ hκ).1 v o).mp) hc
    · exact marked_of_outcomes (fun v o => ((h κ hκ).1 v o).mpr) ((compatible_congr hin).mp hc)
  · rintro ⟨ho, hm⟩ κ hκ
    refine ⟨fun w o => ⟨?_, ?_⟩, fun ω => ⟨?_, ?_⟩⟩
    · exact finite_transfer hX.receptive hX.marked hin
        fun v m hc => (hm v m ⟨κ, hκ, hc⟩).mp
    · exact finite_transfer hY.receptive hY.marked hin'
        fun v m hc => (hm v m ⟨κ, hκ, (compatible_congr hin').mp hc⟩).mpr
    · exact infinite_transfer hY.branching hY.progress hin
        fun v hc => (ho v ⟨κ, hκ, hc⟩).mp
    · exact infinite_transfer hX.branching hX.progress hin'
        fun v hc => (ho v ⟨κ, hκ, (compatible_congr hin').mp hc⟩).mpr

/-- Sufficiency in Theorem V: equal open and marked languages give exactness. The proof
uses only the `Sound` part of `WellFormed`. -/
theorem exact_of_languages (hX : X.WellFormed legal st) (hY : Y.WellFormed legal st')
    (hin : ∀ a, X.input a ↔ Y.input a) (ho : OpenLanguagesEqual X st Y st')
    (hm : MarkedLanguagesEqual X st Y st') : Exact legal X st Y st' :=
  exact_iff_exactOn_univ.mpr <| (exact_on_iff hX.sound hY.sound hin).mpr
    ⟨fun w _ => ho w, fun w m _ => hm w m⟩

/-- Necessity in Theorem V: exactness under every context gives equal open and marked
languages. It needs `InputsAtCuts` (through `adm_of_reach`) and a nonempty alphabet
(through `Context.follow`). -/
theorem languages_of_exact [Nonempty A] (hX : X.WellFormed legal st)
    (hY : Y.WellFormed legal st') (h : Exact legal X st Y st') :
    OpenLanguagesEqual X st Y st' ∧ MarkedLanguagesEqual X st Y st' := by
  refine ⟨fun w => ⟨fun ho => ?_, fun ho => ?_⟩, fun w m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨p, hp⟩ := ho
    exact open_of_outcomes hX.receptive hX.progress (fun v o => ((h _).1 v o).mp)
      (fun ω => ((h _).2 ω).mp) (compatible_follow (adm_of_reach hX.receptive hX.cuts hp))
      ⟨p, hp⟩
  · obtain ⟨q, hq⟩ := ho
    exact open_of_outcomes hY.receptive hY.progress (fun v o => ((h _).1 v o).mpr)
      (fun ω => ((h _).2 ω).mpr) (compatible_follow (adm_of_reach hY.receptive hY.cuts hq))
      ⟨q, hq⟩
  · obtain ⟨p, hp, ht, hk⟩ := hm
    exact marked_of_outcomes (fun v o => ((h _).1 v o).mp)
      (compatible_follow (adm_of_reach hX.receptive hX.cuts hp)) ⟨p, hp, ht, hk⟩
  · obtain ⟨q, hq, ht, hk⟩ := hm
    exact marked_of_outcomes (fun v o => ((h _).1 v o).mpr)
      (compatible_follow (adm_of_reach hY.receptive hY.cuts hq)) ⟨q, hq, ht, hk⟩

/-- Theorem V. For two well-formed anchored systems with one input predicate,
exactness under every context holds if and only if the open languages and the marked
languages agree. `exact_iff_masked` states the same without `InputsAtCuts`, with
equality on `Adm` only. -/
theorem exact_iff [Nonempty A] (hX : X.WellFormed legal st) (hY : Y.WellFormed legal st')
    (hin : ∀ a, X.input a ↔ Y.input a) :
    Exact legal X st Y st' ↔ OpenLanguagesEqual X st Y st' ∧ MarkedLanguagesEqual X st Y st' :=
  ⟨languages_of_exact hX hY, fun h => exact_of_languages hX hY hin h.1 h.2⟩

/-- Masked Theorem V. For two sound systems with one input predicate over a nonempty
alphabet, exactness under every context holds if and only if the open and the marked
languages agree on `Adm`. It needs no `InputsAtCuts`. It needs a nonempty alphabet for
`compatibles_univ`. -/
theorem exact_iff_masked [Nonempty A] (hX : X.Sound legal st) (hY : Y.Sound legal st')
    (hin : ∀ a, X.input a ↔ Y.input a) :
    Exact legal X st Y st' ↔ OpenEqualOn (Adm X.input legal) X st Y st' ∧
      MarkedEqualOn (Adm X.input legal) X st Y st' := by
  have hP : Compatibles X.input (Set.univ : Set (Context legal)) = Adm X.input legal :=
    funext fun _ => propext compatibles_univ
  rw [exact_iff_exactOn_univ, exact_on_iff hX hY hin, hP]

/-- With `InputsAtCuts` on both sides, open-language equality on `Adm` is open-language
equality: every open word is in `Adm` (`adm_of_reach`). -/
theorem openLanguagesEqual_iff_masked (hX : X.WellFormed legal st)
    (hY : Y.WellFormed legal st') (hin : ∀ a, X.input a ↔ Y.input a) :
    OpenLanguagesEqual X st Y st' ↔ OpenEqualOn (Adm X.input legal) X st Y st' := by
  refine ⟨fun h w _ => h w, fun h w => ⟨fun ho => ?_, fun ho => ?_⟩⟩
  · obtain ⟨p, hp⟩ := ho
    exact (h w (adm_of_reach hX.receptive hX.cuts hp)).mp ⟨p, hp⟩
  · obtain ⟨q, hq⟩ := ho
    exact (h w ((adm_congr hin).mpr (adm_of_reach hY.receptive hY.cuts hq))).mpr ⟨q, hq⟩

/-- With `InputsAtCuts` on both sides, marked-language equality on `Adm` is
marked-language equality: every marked word is in `Adm` (`adm_of_reach`). -/
theorem markedLanguagesEqual_iff_masked (hX : X.WellFormed legal st)
    (hY : Y.WellFormed legal st') (hin : ∀ a, X.input a ↔ Y.input a) :
    MarkedLanguagesEqual X st Y st' ↔ MarkedEqualOn (Adm X.input legal) X st Y st' := by
  refine ⟨fun h w m _ => h w m, fun h w m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨p, hp, ht, hk⟩ := hm
    exact (h w m (adm_of_reach hX.receptive hX.cuts hp)).mp ⟨p, hp, ht, hk⟩
  · obtain ⟨q, hq, ht, hk⟩ := hm
    exact (h w m ((adm_congr hin).mpr (adm_of_reach hY.receptive hY.cuts hq))).mpr
      ⟨q, hq, ht, hk⟩

end Pair

end Minerva.Transition.Exactness

/-- info: 'Minerva.Transition.OpenLanguage.System.Sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Sound

/-- info: 'Minerva.Transition.OpenLanguage.System.WellFormed.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.WellFormed.sound

/-- info: 'Minerva.Transition.Exactness.Context' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Context

/-- info: 'Minerva.Transition.Exactness.Compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Compatible

/-- info: 'Minerva.Transition.Exactness.Adm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Adm

/-- info: 'Minerva.Transition.Exactness.Compatibles' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Compatibles

/-- info: 'Minerva.Transition.Exactness.compatible_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.compatible_iff

/-- info: 'Minerva.Transition.Exactness.Adm.of_compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Adm.of_compatible

/-- info: 'Minerva.Transition.Exactness.adm_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.adm_congr

/-- info: 'Minerva.Transition.Exactness.Context.follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Context.follow

/-- info: 'Minerva.Transition.Exactness.compatible_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.compatible_follow

/-- info: 'Minerva.Transition.Exactness.compatibles_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.compatibles_univ

/-- info: 'Minerva.Transition.Exactness.compatible_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.compatible_congr

/-- info: 'Minerva.Transition.Exactness.Compatible.of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Compatible.of_prefix

/-- info: 'Minerva.Transition.Exactness.Compatible.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Compatible.snoc

/-- info: 'Minerva.Transition.Exactness.Stuck' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Stuck

/-- info: 'Minerva.Transition.Exactness.FiniteOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.FiniteOutcome

/-- info: 'Minerva.Transition.Exactness.InfiniteOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.InfiniteOutcome

/-- info: 'Minerva.Transition.Exactness.Exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.Exact

/-- info: 'Minerva.Transition.Exactness.ExactOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.ExactOn

/-- info: 'Minerva.Transition.Exactness.OpenEqualOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.OpenEqualOn

/-- info: 'Minerva.Transition.Exactness.MarkedEqualOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.MarkedEqualOn

/-- info: 'Minerva.Transition.Exactness.exact_iff_exactOn_univ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.exact_iff_exactOn_univ

/-- info: 'Minerva.Transition.Exactness.adm_of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.adm_of_reach

/-- info: 'Minerva.Transition.Exactness.legal_of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.legal_of_reach

/-- info: 'Minerva.Transition.Exactness.not_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.not_stuck

/-- info: 'Minerva.Transition.Exactness.successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.successor

/-- info: 'Minerva.Transition.Exactness.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.extend

/-- info: 'Minerva.Transition.Exactness.finite_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.finite_transfer

/-- info: 'Minerva.Transition.Exactness.infinite_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.infinite_transfer

/-- info: 'Minerva.Transition.Exactness.open_of_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.open_of_outcomes

/-- info: 'Minerva.Transition.Exactness.marked_of_outcomes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.marked_of_outcomes

/-- info: 'Minerva.Transition.Exactness.exact_on_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.exact_on_iff

/-- info: 'Minerva.Transition.Exactness.exact_of_languages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.exact_of_languages

/-- info: 'Minerva.Transition.Exactness.languages_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.languages_of_exact

/-- info: 'Minerva.Transition.Exactness.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.exact_iff

/-- info: 'Minerva.Transition.Exactness.exact_iff_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.exact_iff_masked

/-- info: 'Minerva.Transition.Exactness.openLanguagesEqual_iff_masked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.openLanguagesEqual_iff_masked

/-- info: 'Minerva.Transition.Exactness.markedLanguagesEqual_iff_masked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Exactness.markedLanguagesEqual_iff_masked

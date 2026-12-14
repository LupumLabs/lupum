import Minerva.Transition.Adapter

set_option autoImplicit false

/-!
# Quotients and separated cut words of an adapter transducer

 T7 over the generic adapter model. `Transducer.Congruence` is an output-respecting
right congruence over the cut alphabet: Observe per delivery, Receipt per receipt, and
Choose per view and private value, with the encoding as the only output.
`Transducer.quotient` gives the quotient transducer T/s: Observe, Choose, and Receipt read
a representative of a class. `quotientRel` keeps the plant state and maps each memory to
its class. It is a bisimulation of C x T and C x T/s (`quotient_bisimulation`), and
related states have the same mark (`mark_quotient`). `Transducer.OneRoot` is the
operation-reset law: one root memory, every initial view starts there, and every Choose
returns to it. The quotient keeps the law with the class of the root. The language and
exactness consequences are in `Minerva.Integration.AdapterQuotient`.

Separated cut words, the lower dual of T7 and the certificate that names.
`Transducer.run T m w` is the memory of T after the cut word `w` (Observe deliveries and
Receipt receipts) from `m`, and `Transducer.out` is the encoding of a Choose entry.
`Transducer.Separates T m₀ p` holds when, for two distinct indices, a common suffix and a
Choose argument give different encodings after the two words of `p`. Separated words reach
pairwise distinct memories (`Separates.injective`), so their count bounds the memories
(`Separates.card_le`). No output-respecting right congruence relates two separated memories
(`Separates.not_rel`), and T/s separates the same words (`Separates.quotient`): the quotient
never merges separated memories. `SeparatedSet` is a plant property: exactness distinguishes
each pair of its words by one experiment (`Distinguished`). `SeparatedSet.card_le` and
`SeparatedSet.card_le_fin` bound every exact adapter with well-formed sides: it has at least
as many memories as the set has words. No `OneRoot` premise enters, so the bound holds in
every memory law. `confined_of_marked` and `confined_of_open` read a refused encoding off a
Choose-free, Letter-free path of C from an anchor (`Plant.CutPath`) through the necessity
direction of Theorem V (`languages_of_exact`); they need a nonempty alphabet.
`CaseSplit.Certifies.le` bounds every adapter of a case split on the encodings at free
positions: each adapter lies under one leaf, and the separation of that leaf bounds it.
`Separation.le_four_of_1111000` and `Separation.three_le_of_firstBit` evaluate the bound at
the profile level. The module states no plant-level instance and no minimum.
-/

namespace Minerva.Transition.Adapter

open MinervaOrder.Spine OpenLanguage

universe uS uC uL uD uV uZ uU uR uI uM uι

variable {S : Type uS} {C : Type uC} {L : Type uL} {D : Type uD} {V : Type uV} {Z : Type uZ}
  {U : Type uU} {R : Type uR} {I : Type uI} {Mem : Type uM}

/-- `s` is an output-respecting right congruence of T over the cut alphabet. For two
related memories, each Choose on a view and a private value gives the same encoding and
related next memories, and each Observe and each Receipt gives related next memories. -/
structure Transducer.Congruence (T : Transducer Mem I D V Z U R) (s : Setoid Mem) : Prop where
  choose_out : ∀ ⦃m m'⦄, s m m' → ∀ v z, (T.choose m v z).1 = (T.choose m' v z).1
  choose_next : ∀ ⦃m m'⦄, s m m' → ∀ v z, s (T.choose m v z).2 (T.choose m' v z).2
  observe : ∀ ⦃m m'⦄, s m m' → ∀ d, s (T.observe m d) (T.observe m' d)
  receipt : ∀ ⦃m m'⦄, s m m' → ∀ r, s (T.receipt m r) (T.receipt m' r)

/-- The quotient transducer T/s. Its memories are the classes of `s`, and the initial
memory of a view is the class of its initial memory in T. Observe, Choose, and Receipt
read a representative of a class; the congruence makes the result independent of the
representative. -/
def Transducer.quotient (T : Transducer Mem I D V Z U R) (s : Setoid Mem)
    (hs : T.Congruence s) : Transducer (Quotient s) I D V Z U R where
  init i := Quotient.mk s (T.init i)
  observe k d := Quotient.map (T.observe · d) (fun _ _ h => hs.observe h d) k
  choose k v z := Quotient.lift
    (fun m => ((T.choose m v z).1, Quotient.mk s (T.choose m v z).2))
    (fun _ _ h => Prod.ext (hs.choose_out h v z) (Quotient.sound (hs.choose_next h v z))) k
  receipt k r := Quotient.map (T.receipt · r) (fun _ _ h => hs.receipt h r) k

/-- A state of C x T and a state of C x T/s are related when they have the same plant
state and the second memory is the class of the first. -/
def quotientRel (s : Setoid Mem) (p : C × Mem) (q : C × Quotient s) : Prop :=
  p.1 = q.1 ∧ Quotient.mk s p.2 = q.2

/-- The relation is the graph of the map that keeps the plant state and takes the class of
the memory. -/
theorem quotientRel_iff {s : Setoid Mem} {p : C × Mem} {q : C × Quotient s} :
    quotientRel s p q ↔ q = (p.1, Quotient.mk s p.2) :=
  ⟨fun ⟨h1, h2⟩ => Prod.ext h1.symm h2.symm, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- At an anchor, the start of C x T and the start of C x T/s are related: they have the
same candidate state, and the initial memory of T/s is the class of the initial memory of
T. -/
theorem quotientRel_start {T : Transducer Mem I D V Z U R} {s : Setoid Mem}
    (hs : T.Congruence s) (a : Anchor S C I) :
    quotientRel s (a.start T) (a.start (T.quotient s hs)) :=
  ⟨rfl, rfl⟩

/-- T7 as a bisimulation: `quotientRel` is a bisimulation of C x T and C x T/s. Letter and
Silent rows keep both memories; Observe, Choose, and Receipt rows move the memory and its
class together, and a Choose row reads the same encoding on both sides. -/
theorem quotient_bisimulation (input : L → Prop) (P : Plant C L D V Z U R)
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s) :
    Bisimulation (product input P T).lts (product input P (T.quotient s hs)).lts
      (quotientRel s) := by
  constructor
  · rintro ⟨c, m⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ (_ | a) ⟨c', m'⟩ h
    · refine ⟨(c', Quotient.mk s m'), ?_, rfl, rfl⟩
      rcases h with ⟨h, rfl⟩ | ⟨d, h, rfl⟩ | ⟨v, z, ts, h, rfl, rfl⟩ | ⟨r, h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨d, h, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨v, z, ts, h, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, h, rfl⟩))
    · obtain ⟨h, rfl⟩ := h
      exact ⟨(c', Quotient.mk s m'), ⟨h, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, _⟩ ⟨c, m⟩ ⟨rfl, rfl⟩ (_ | a) ⟨c', k'⟩ h
    · rcases h with ⟨h, rfl⟩ | ⟨d, h, rfl⟩ | ⟨v, z, ts, h, rfl, rfl⟩ | ⟨r, h, rfl⟩
      · exact ⟨(c', m), Or.inl ⟨h, rfl⟩, rfl, rfl⟩
      · exact ⟨(c', T.observe m d), Or.inr (Or.inl ⟨d, h, rfl⟩), rfl, rfl⟩
      · exact ⟨(ts (T.choose m v z).1, (T.choose m v z).2),
          Or.inr (Or.inr (Or.inl ⟨v, z, ts, h, rfl, rfl⟩)), rfl, rfl⟩
      · exact ⟨(c', T.receipt m r), Or.inr (Or.inr (Or.inr ⟨r, h, rfl⟩)), rfl, rfl⟩
    · obtain ⟨h, rfl⟩ := h
      exact ⟨(c', m), ⟨h, rfl⟩, rfl, rfl⟩

/-- Related states have the same mark: a mark reads the plant state only. -/
theorem mark_quotient (input : L → Prop) (P : Plant C L D V Z U R)
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    {p : C × Mem} {q : C × Quotient s} (h : quotientRel s p q) :
    (product input P T).mark p = (product input P (T.quotient s hs)).mark q :=
  congrArg P.mark h.1

/-- The operation-reset law: one root memory `r`; every initial view starts at `r`, and
every Choose returns to `r`. -/
def Transducer.OneRoot (T : Transducer Mem I D V Z U R) (r : Mem) : Prop :=
  (∀ i, T.init i = r) ∧ ∀ m v z, (T.choose m v z).2 = r

/-- The quotient keeps the operation-reset law, with the class of the root as its root. -/
theorem Transducer.OneRoot.quotient {T : Transducer Mem I D V Z U R} {r : Mem}
    (h : T.OneRoot r) (s : Setoid Mem) (hs : T.Congruence s) :
    (T.quotient s hs).OneRoot (Quotient.mk s r) :=
  ⟨fun i => congrArg (Quotient.mk s) (h.1 i),
    fun k v z => Quotient.inductionOn k fun m => congrArg (Quotient.mk s) (h.2 m v z)⟩

/-! ## Separated cut words

The lower dual of T7, the certificate that names. A separated set holds cut words that
each exact adapter with well-formed sides distinguishes by one experiment per pair, so each
such adapter has at least as many memories as the set has words. -/

open Exactness

/-! ### Cut words -/

/-- The memory of T after one cut from `m`: an Observe delivery or a Receipt receipt. -/
def Transducer.cut (T : Transducer Mem I D V Z U R) (m : Mem) : D ⊕ R → Mem
  | .inl d => T.observe m d
  | .inr r => T.receipt m r

/-- The memory of T after the cut word `w` from `m`. -/
def Transducer.run (T : Transducer Mem I D V Z U R) (m : Mem) (w : List (D ⊕ R)) : Mem :=
  w.foldl T.cut m

/-- The encoding of T at memory `m` on view `v` and private value `z`. -/
def Transducer.out (T : Transducer Mem I D V Z U R) (m : Mem) (v : V) (z : Z) : U :=
  (T.choose m v z).1

/-- A run over `w ++ x` is the run over `x` from the memory after `w`. -/
theorem Transducer.run_append (T : Transducer Mem I D V Z U R) (m : Mem)
    (w x : List (D ⊕ R)) : T.run m (w ++ x) = T.run (T.run m w) x :=
  List.foldl_append ..

/-! ### Separation by one transducer -/

/-- T separates the cut words `p` from `m₀`: for two distinct indices, a common suffix and a
Choose argument give different encodings after the two words. -/
def Transducer.Separates (T : Transducer Mem I D V Z U R) (m₀ : Mem) {ι : Type uι}
    (p : ι → List (D ⊕ R)) : Prop :=
  ∀ k l, k ≠ l → ∃ x v z, T.out (T.run m₀ (p k ++ x)) v z ≠ T.out (T.run m₀ (p l ++ x)) v z

/-- Separated words reach pairwise distinct memories. -/
theorem Transducer.Separates.injective {T : Transducer Mem I D V Z U R} {m₀ : Mem}
    {ι : Type uι} {p : ι → List (D ⊕ R)} (h : T.Separates m₀ p) :
    Function.Injective fun k => T.run m₀ (p k) := by
  intro k l hkl
  by_contra hne
  obtain ⟨x, v, z, hx⟩ := h k l hne
  apply hx
  rw [T.run_append, T.run_append]
  exact congrArg (fun m => T.out (T.run m x) v z) hkl

/-- The pigeonhole: a separated family has at most as many words as T has memories. -/
theorem Transducer.Separates.card_le [Fintype Mem] {T : Transducer Mem I D V Z U R}
    {m₀ : Mem} {ι : Type uι} [Fintype ι] {p : ι → List (D ⊕ R)} (h : T.Separates m₀ p) :
    Fintype.card ι ≤ Fintype.card Mem :=
  Fintype.card_le_of_injective _ h.injective

/-- A right congruence of T relates the memories after a common suffix from two related
memories. -/
theorem Transducer.Congruence.run {T : Transducer Mem I D V Z U R} {s : Setoid Mem}
    (hs : T.Congruence s) {m m' : Mem} (h : s m m') (w : List (D ⊕ R)) :
    s (T.run m w) (T.run m' w) := by
  induction w generalizing m m' with
  | nil => exact h
  | cons c w ih =>
    cases c with
    | inl d => exact ih (hs.observe h d)
    | inr r => exact ih (hs.receipt h r)

/-- The dual of T7: no output-respecting right congruence relates the memories after two
separated words. -/
theorem Transducer.Separates.not_rel {T : Transducer Mem I D V Z U R} {m₀ : Mem}
    {ι : Type uι} {p : ι → List (D ⊕ R)} (h : T.Separates m₀ p) {s : Setoid Mem}
    (hs : T.Congruence s) {k l : ι} (hkl : k ≠ l) : ¬ s (T.run m₀ (p k)) (T.run m₀ (p l)) := by
  intro hr
  obtain ⟨x, v, z, hx⟩ := h k l hkl
  apply hx
  rw [T.run_append, T.run_append]
  exact hs.choose_out (hs.run hr x) v z

/-- The run of T/s is the class of the run of T. -/
theorem Transducer.quotient_run {T : Transducer Mem I D V Z U R} {s : Setoid Mem}
    (hs : T.Congruence s) (m : Mem) (w : List (D ⊕ R)) :
    (T.quotient s hs).run (Quotient.mk s m) w = Quotient.mk s (T.run m w) := by
  induction w generalizing m with
  | nil => rfl
  | cons c w ih =>
    cases c with
    | inl d => exact ih (T.observe m d)
    | inr r => exact ih (T.receipt m r)

/-- T/s separates what T separates, from the class of the start. The quotient T7
never merges separated memories, so it keeps at least as many memories as a separated family
has words. -/
theorem Transducer.Separates.quotient {T : Transducer Mem I D V Z U R} {m₀ : Mem}
    {ι : Type uι} {p : ι → List (D ⊕ R)} (h : T.Separates m₀ p) {s : Setoid Mem}
    (hs : T.Congruence s) : (T.quotient s hs).Separates (Quotient.mk s m₀) p := by
  intro k l hkl
  obtain ⟨x, v, z, hx⟩ := h k l hkl
  refine ⟨x, v, z, ?_⟩
  rw [Transducer.quotient_run, Transducer.quotient_run]
  exact hx

/-- Separation from one experiment per ordered pair of a `Fin n` family. -/
theorem Transducer.separates_of_lt {n : ℕ} {T : Transducer Mem I D V Z U R} {m₀ : Mem}
    {p : Fin n → List (D ⊕ R)}
    (h : ∀ k l : Fin n, k < l →
      ∃ x v z, T.out (T.run m₀ (p k ++ x)) v z ≠ T.out (T.run m₀ (p l ++ x)) v z) :
    T.Separates m₀ p := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h' | h'
  · exact h k l h'
  · obtain ⟨x, v, z, hx⟩ := h l k h'
    exact ⟨x, v, z, Ne.symm hx⟩

/-! ### Separated sets of a plant -/

/-- `Confined Mem legal input H P anchors i w v z A`: each adapter over `Mem` that makes C
exact, with H and C x T well formed at each anchor, gives an encoding in `A` on view `v` and
private value `z` at its memory after the cut word `w` from the initial memory of view
`i`. -/
def Confined (Mem : Type uM) (legal : Anchor S C I → List L → L → Prop) (input : L → Prop)
    (H : Canonical S L) (P : Plant C L D V Z U R) (anchors : Set (Anchor S C I)) (i : I)
    (w : List (D ⊕ R)) (v : V) (z : Z) (A : Set U) : Prop :=
  ∀ T : Transducer Mem I D V Z U R,
    (∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical) →
    (∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T)) →
    AdapterExact legal input H P T anchors → T.out (T.run (T.init i) w) v z ∈ A

section Confined

variable {legal : Anchor S C I → List L → L → Prop} {input : L → Prop} {H : Canonical S L}
  {P : Plant C L D V Z U R} {anchors : Set (Anchor S C I)} {i : I} {w : List (D ⊕ R)}
  {v : V} {z : Z}

/-- Two confinements at one entry give their intersection. -/
theorem Confined.inter {A B : Set U} (hA : Confined Mem legal input H P anchors i w v z A)
    (hB : Confined Mem legal input H P anchors i w v z B) :
    Confined Mem legal input H P anchors i w v z (A ∩ B) :=
  fun T hH hC hT => ⟨hA T hH hC hT, hB T hH hC hT⟩

/-- A confinement holds for each larger set. -/
theorem Confined.mono {A B : Set U} (hAB : A ⊆ B)
    (hA : Confined Mem legal input H P anchors i w v z A) :
    Confined Mem legal input H P anchors i w v z B :=
  fun T hH hC hT => hAB (hA T hH hC hT)

end Confined

/-- Exactness distinguishes the cut words `u` and `u'` at initial view `i` by the experiment
`x`, `v`, `z`: each adapter over `Mem` that makes C exact, with H and C x T well formed at
each anchor, gives different encodings after `u ++ x` and `u' ++ x`. A T with equal
encodings there is not exact. -/
def Distinguished (Mem : Type uM) (legal : Anchor S C I → List L → L → Prop)
    (input : L → Prop) (H : Canonical S L) (P : Plant C L D V Z U R)
    (anchors : Set (Anchor S C I)) (i : I) (u u' x : List (D ⊕ R)) (v : V) (z : Z) : Prop :=
  ∀ T : Transducer Mem I D V Z U R,
    (∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical) →
    (∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T)) →
    AdapterExact legal input H P T anchors →
    T.out (T.run (T.init i) (u ++ x)) v z ≠ T.out (T.run (T.init i) (u' ++ x)) v z

/-- A separated set of cut words at initial view `i`: exactness distinguishes each pair of
distinct indices by one experiment. The experiment is fixed before the adapter. -/
def SeparatedSet (Mem : Type uM) (legal : Anchor S C I → List L → L → Prop)
    (input : L → Prop) (H : Canonical S L) (P : Plant C L D V Z U R)
    (anchors : Set (Anchor S C I)) (i : I) {ι : Type uι} (p : ι → List (D ⊕ R)) : Prop :=
  ∀ k l, k ≠ l → ∃ x v z, Distinguished Mem legal input H P anchors i (p k) (p l) x v z

section Separated

variable {legal : Anchor S C I → List L → L → Prop} {input : L → Prop} {H : Canonical S L}
  {P : Plant C L D V Z U R} {anchors : Set (Anchor S C I)} {i : I} {ι : Type uι}
  {p : ι → List (D ⊕ R)} {T : Transducer Mem I D V Z U R}

/-- Disjoint confinements at the two endpoints of an experiment distinguish its words. -/
theorem Distinguished.of_confined {u u' x : List (D ⊕ R)} {v : V} {z : Z} {A B : Set U}
    (hAB : Disjoint A B) (hA : Confined Mem legal input H P anchors i (u ++ x) v z A)
    (hB : Confined Mem legal input H P anchors i (u' ++ x) v z B) :
    Distinguished Mem legal input H P anchors i u u' x v z := by
  intro T hH hC hT he
  have h1 := hA T hH hC hT
  have h2 := hB T hH hC hT
  rw [he] at h1
  exact Set.disjoint_left.mp hAB h1 h2

/-- Every exact adapter with well-formed sides separates a separated set from the initial
memory of its view. -/
theorem SeparatedSet.separates (h : SeparatedSet Mem legal input H P anchors i p)
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T))
    (hT : AdapterExact legal input H P T anchors) : T.Separates (T.init i) p := by
  intro k l hkl
  obtain ⟨x, v, z, hd⟩ := h k l hkl
  exact ⟨x, v, z, hd T hH hC hT⟩

/-- An exact adapter with well-formed sides reaches pairwise distinct memories after the
words of a separated set. -/
theorem SeparatedSet.run_injective (h : SeparatedSet Mem legal input H P anchors i p)
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T))
    (hT : AdapterExact legal input H P T anchors) :
    Function.Injective fun k => T.run (T.init i) (p k) :=
  (h.separates hH hC hT).injective

/-- The bound: every exact adapter with well-formed sides has at least as many
memories as a separated set has words. No `OneRoot` premise enters, so the bound holds in
every memory law. -/
theorem SeparatedSet.card_le [Fintype Mem] [Fintype ι]
    (h : SeparatedSet Mem legal input H P anchors i p)
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T))
    (hT : AdapterExact legal input H P T anchors) : Fintype.card ι ≤ Fintype.card Mem :=
  (h.separates hH hC hT).card_le

/-- The bound over `Fin m`: an exact adapter with `m` memories and well-formed
sides gives `|ι| ≤ m`. -/
theorem SeparatedSet.card_le_fin [Fintype ι] {m : ℕ} {T : Transducer (Fin m) I D V Z U R}
    (h : SeparatedSet (Fin m) legal input H P anchors i p)
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T))
    (hT : AdapterExact legal input H P T anchors) : Fintype.card ι ≤ m := by
  simpa using h.card_le hH hC hT

end Separated

/-! ### The local forcing lemma -/

/-- A path of C with Silent, Observe and Receipt rows only. Its cuts spell `w`. -/
inductive Plant.CutPath (P : Plant C L D V Z U R) : C → List (D ⊕ R) → C → Prop
  | nil (c : C) : P.CutPath c [] c
  | silent {c c' c'' : C} {w : List (D ⊕ R)} :
      P.silent c c' → P.CutPath c' w c'' → P.CutPath c w c''
  | observe {c c' c'' : C} {d : D} {w : List (D ⊕ R)} :
      P.observe c d c' → P.CutPath c' w c'' → P.CutPath c (.inl d :: w) c''
  | receipt {c c' c'' : C} {r : R} {w : List (D ⊕ R)} :
      P.receipt c r c' → P.CutPath c' w c'' → P.CutPath c (.inr r :: w) c''

/-- A path of C with Silent and Letter rows only. Its letters spell `x`. -/
inductive Plant.Plain (P : Plant C L D V Z U R) (c : C) : List L → C → Prop
  | nil : P.Plain c [] c
  | silent {x : List L} {c' c'' : C} : P.Plain c x c' → P.silent c' c'' → P.Plain c x c''
  | letter {x : List L} {a : L} {c' c'' : C} :
      P.Plain c x c' → P.letter c' a c'' → P.Plain c (x ++ [a]) c''

/-- C has no row at `c`. -/
def Plant.Terminal (P : Plant C L D V Z U R) (c : C) : Prop :=
  (∀ a c', ¬ P.letter c a c') ∧ (∀ c', ¬ P.silent c c') ∧ (∀ d c', ¬ P.observe c d c') ∧
    (∀ v z ts, ¬ P.choose c v z ts) ∧ (∀ r c', ¬ P.receipt c r c')

section Forcing

variable (input : L → Prop) {P : Plant C L D V Z U R} (T : Transducer Mem I D V Z U R)

/-- A cut path is a silent run of C x T: the memory follows the cuts. -/
theorem reach_of_cutPath {c c' : C} {w : List (D ⊕ R)} (h : P.CutPath c w c') (m : Mem) :
    (product input P T).Reach (c, m) [] (c', T.run m w) := by
  induction h generalizing m with
  | nil c => exact .nil
  | @silent c c' c'' w hs _ ih =>
    have h1 : (product input P T).Reach (c, m) [] (c', m) := .silent .nil (Or.inl ⟨hs, rfl⟩)
    exact h1.trans (ih m)
  | @observe c c' c'' d w ho _ ih =>
    have h1 : (product input P T).Reach (c, m) [] (c', T.observe m d) :=
      .silent .nil (Or.inr (Or.inl ⟨d, ho, rfl⟩))
    exact h1.trans (ih (T.observe m d))
  | @receipt c c' c'' r w hr _ ih =>
    have h1 : (product input P T).Reach (c, m) [] (c', T.receipt m r) :=
      .silent .nil (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩)))
    exact h1.trans (ih (T.receipt m r))

/-- A plain path is a run of C x T that keeps the memory. -/
theorem reach_of_plain {c c' : C} {x : List L} (h : P.Plain c x c') (m : Mem) :
    (product input P T).Reach (c, m) x (c', m) := by
  induction h with
  | nil => exact .nil
  | silent _ hs ih => exact .silent ih (Or.inl ⟨hs, rfl⟩)
  | letter _ hl ih => exact .letter ih ⟨hl, rfl⟩

/-- A state of C without rows is terminal in C x T. -/
theorem terminal_product {c : C} (h : P.Terminal c) (m : Mem) :
    (product input P T).lts.Terminal (c, m) := by
  intro l q hq
  obtain ⟨hl, hs, ho, hc, hr⟩ := h
  cases l with
  | none =>
    rcases hq with ⟨h', -⟩ | ⟨d, h', -⟩ | ⟨v, z, ts, h', -, -⟩ | ⟨r, h', -⟩
    · exact hs _ h'
    · exact ho _ _ h'
    · exact hc _ _ _ h'
    · exact hr _ _ h'
  | some a => exact hl _ _ hq.1

/-- The Choose step: at a Choose row of C, C x T moves to the target of the encoding of T. -/
theorem reach_choose {c : C} {v : V} {z : Z} {ts : U → C} (hc : P.choose c v z ts) (m : Mem) :
    (product input P T).Reach (c, m) [] (ts (T.out m v z), (T.choose m v z).2) :=
  .silent .nil (Or.inr (Or.inr (Or.inl ⟨v, z, ts, hc, rfl, rfl⟩)))

end Forcing

section Lemmas

variable {legal : Anchor S C I → List L → L → Prop} {input : L → Prop} {H : Canonical S L}
  {P : Plant C L D V Z U R} {anchors : Set (Anchor S C I)}

/-- The local forcing lemma, mark form. A Choose-free, Letter-free path of C from an anchor
spells the cut word `w` and reaches a Choose row; after the target of encoding `u`, a
Silent and Letter path spells `x` and ends at a state without rows that has mark `k`; and H
does not end `x` with `k`. Then each exact adapter with well-formed sides refuses `u` there:
otherwise C x T ends `x` with `k`, and the necessity direction of Theorem V
(`languages_of_exact`) gives the same for H. -/
theorem confined_of_marked [Nonempty L] {a : Anchor S C I} (ha : a ∈ anchors)
    {w : List (D ⊕ R)} {c : C} (hw : P.CutPath a.candidate w c) {v : V} {z : Z}
    {ts : U → C} (hc : P.choose c v z ts) {u : U} {x : List L} {t : C}
    (hx : P.Plain (ts u) x t) (ht : P.Terminal t) {k : Mark} (hk : P.mark t = some k)
    (hH : ¬ (H.system input).Marked a.canonical x k) (Mem : Type uM) :
    Confined Mem legal input H P anchors a.initialView w v z {e | e ≠ u} := by
  intro T hHw hCw hT he
  have hm := (languages_of_exact (hHw a ha) (hCw a ha) (hT a ha)).2
  apply hH
  refine (hm x k).mpr ⟨(t, (T.choose (T.run (T.init a.initialView) w) v z).2), ?_,
    terminal_product input T ht _, hk⟩
  have h1 := reach_of_cutPath input T hw (T.init a.initialView)
  have h2 := reach_choose input T hc (T.run (T.init a.initialView) w)
  have h3 := reach_of_plain input T hx (T.choose (T.run (T.init a.initialView) w) v z).2
  have he' : T.out (T.run (T.init a.initialView) w) v z = u := he
  rw [he'] at h2
  exact (h1.trans h2).trans h3

/-- The local forcing lemma, open form: as `confined_of_marked`, with a word `x` after the
target of `u` that H does not admit. With `x = [l]`, it is a letter that H lacks. -/
theorem confined_of_open [Nonempty L] {a : Anchor S C I} (ha : a ∈ anchors)
    {w : List (D ⊕ R)} {c : C} (hw : P.CutPath a.candidate w c) {v : V} {z : Z}
    {ts : U → C} (hc : P.choose c v z ts) {u : U} {x : List L} {t : C}
    (hx : P.Plain (ts u) x t) (hH : ¬ (H.system input).Open a.canonical x) (Mem : Type uM) :
    Confined Mem legal input H P anchors a.initialView w v z {e | e ≠ u} := by
  intro T hHw hCw hT he
  have ho := (languages_of_exact (hHw a ha) (hCw a ha) (hT a ha)).1
  apply hH
  refine (ho x).mpr ⟨(t, (T.choose (T.run (T.init a.initialView) w) v z).2), ?_⟩
  have h1 := reach_of_cutPath input T hw (T.init a.initialView)
  have h2 := reach_choose input T hc (T.run (T.init a.initialView) w)
  have h3 := reach_of_plain input T hx (T.choose (T.run (T.init a.initialView) w) v z).2
  have he' : T.out (T.run (T.init a.initialView) w) v z = u := he
  rw [he'] at h2
  exact (h1.trans h2).trans h3

end Lemmas

/-! ### The case split -/

/-- A case split on the encodings at free positions. A node branches on the encoding at
the memory after `w` on view `v` and private value `z`; a leaf holds `n` cut words. -/
inductive CaseSplit (D : Type uD) (R : Type uR) (V : Type uV) (Z : Type uZ) (U : Type uU)
  | leaf (n : ℕ) (p : Fin n → List (D ⊕ R))
  | node (w : List (D ⊕ R)) (v : V) (z : Z) (child : U → CaseSplit D R V Z U)

/-- `t.Certifies i k good`: at a leaf, the family has at least `k` words and each adapter in
`good` separates it from the initial memory of view `i`; at a node, each child certifies for
the adapters in `good` that give its encoding at the position of the node. -/
def CaseSplit.Certifies (i : I) (k : ℕ) :
    CaseSplit D R V Z U → (Transducer Mem I D V Z U R → Prop) → Prop
  | .leaf n p, good => k ≤ n ∧ ∀ T, good T → T.Separates (T.init i) p
  | .node w v z child, good => ∀ e, (child e).Certifies i k
      fun T => good T ∧ T.out (T.run (T.init i) w) v z = e

/-- The case split certifies a lower bound per leaf: every adapter in `good` lies under one
leaf, and the separation of that leaf gives `k ≤ |Mem|`. -/
theorem CaseSplit.Certifies.le [Fintype Mem] {i : I} {k : ℕ} (t : CaseSplit D R V Z U) :
    ∀ {good : Transducer Mem I D V Z U R → Prop}, t.Certifies i k good →
      ∀ T, good T → k ≤ Fintype.card Mem := by
  induction t with
  | leaf n p =>
    rintro good ⟨hk, hs⟩ T hT
    have h := (hs T hT).card_le
    rw [Fintype.card_fin] at h
    omega
  | node w v z child ih =>
    intro good h T hT
    exact ih _ (h _) T ⟨hT, rfl⟩

/-- The case split for exact adapters: a split that certifies `k` for the exact adapters
with well-formed sides bounds each of them. -/
theorem CaseSplit.card_le_of_exact [Fintype Mem] {legal : Anchor S C I → List L → L → Prop}
    {input : L → Prop} {H : Canonical S L} {P : Plant C L D V Z U R}
    {anchors : Set (Anchor S C I)} {i : I} {k : ℕ} {t : CaseSplit D R V Z U}
    (h : t.Certifies i k fun T : Transducer Mem I D V Z U R =>
      (∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical) ∧
      (∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T)) ∧
      AdapterExact legal input H P T anchors)
    {T : Transducer Mem I D V Z U R}
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T))
    (hT : AdapterExact legal input H P T anchors) : k ≤ Fintype.card Mem :=
  CaseSplit.Certifies.le t h T ⟨hH, hC, hT⟩

/-! ### Regressions at the profile level

Binary cuts (`Bool`, no receipts), one view, one private value, binary encodings. The
hypotheses are the forced rows of the profile. At the plant level, `confined_of_marked`
gives such rows; this module states no plant-level instance. -/

namespace Separation

variable {Mem : Type} [Fintype Mem] {I : Type}

/-- Cut 0. -/
abbrev c0 : Bool ⊕ Empty := .inl false
/-- Cut 1. -/
abbrev c1 : Bool ⊕ Empty := .inl true

/-- The encoding of T after a cut word from `m₀`. -/
abbrev outAt (T : Transducer Mem I Bool Unit Unit Bool Empty) (m₀ : Mem)
    (w : List (Bool ⊕ Empty)) : Bool :=
  T.out (T.run m₀ w) () ()

/-- The words e, 0, 1, 01. -/
def words1111000 : Fin 4 → List (Bool ⊕ Empty)
  | 0 => []
  | 1 => [c0]
  | 2 => [c1]
  | 3 => [c0, c1]

/-- The depth-two fixture `1111000`: its forced rows separate e, 0, 1, 01 by six
experiments, so every adapter with these rows has at least 4 memories. -/
theorem le_four_of_1111000 (T : Transducer Mem I Bool Unit Unit Bool Empty) (m₀ : Mem)
    (he : outAt T m₀ [] = true) (h0 : outAt T m₀ [c0] = true) (h1 : outAt T m₀ [c1] = true)
    (h00 : outAt T m₀ [c0, c0] = true) (h01 : outAt T m₀ [c0, c1] = false)
    (h10 : outAt T m₀ [c1, c0] = false) (_h11 : outAt T m₀ [c1, c1] = false) :
    4 ≤ Fintype.card Mem := by
  have hs : T.Separates m₀ words1111000 := by
    refine Transducer.separates_of_lt fun k l hkl => ?_
    fin_cases k <;> fin_cases l <;> simp at hkl
    · exact ⟨[c1], (), (), by simp_all [words1111000]⟩
    · exact ⟨[c0], (), (), by simp_all [words1111000]⟩
    · exact ⟨[], (), (), by simp_all [words1111000]⟩
    · exact ⟨[c0], (), (), by simp_all [words1111000]⟩
    · exact ⟨[], (), (), by simp_all [words1111000]⟩
    · exact ⟨[], (), (), by simp_all [words1111000]⟩
  simpa using hs.card_le

/-- A leaf family of three words. -/
def three (a b c : List (Bool ⊕ Empty)) : Fin 3 → List (Bool ⊕ Empty)
  | 0 => a
  | 1 => b
  | 2 => c

/-- The first-bit split: branch on e, then on 1 (when e gives 0) or on 0 (when e gives 1);
the four leaves hold e, 1, 10; e, 0, 1; e, 0, 1; and e, 0, 00. -/
def firstBitSplit : CaseSplit Bool Empty Unit Unit Bool :=
  .node [] () () fun e => match e with
    | false => .node [c1] () () fun b => match b with
      | false => .leaf 3 (three [] [c1] [c1, c0])
      | true => .leaf 3 (three [] [c0] [c1])
    | true => .node [c0] () () fun b => match b with
      | false => .leaf 3 (three [] [c0] [c1])
      | true => .leaf 3 (three [] [c0] [c0, c0])

omit [Fintype Mem] in
/-- First-bit echo: only the leaves are forced, 00 and 01 to 0 and 10 and 11 to 1. The
forced rows do not fix the encodings at e, 0 and 1, so the split branches on them; each of
the four leaves certifies 3. -/
theorem firstBit_certifies (i : I) :
    firstBitSplit.Certifies (Mem := Mem) i 3 fun T =>
      outAt T (T.init i) [c0, c0] = false ∧ outAt T (T.init i) [c0, c1] = false ∧
      outAt T (T.init i) [c1, c0] = true ∧ outAt T (T.init i) [c1, c1] = true := by
  intro e
  cases e <;> intro b <;> cases b <;> refine ⟨le_rfl, fun T hT => ?_⟩ <;>
    obtain ⟨⟨⟨h00, h01, h10, h11⟩, hε⟩, hb⟩ := hT <;>
    refine Transducer.separates_of_lt fun k l hkl => ?_ <;>
    fin_cases k <;> fin_cases l <;> simp at hkl
  all_goals first
    | (refine ⟨[], (), (), ?_⟩; · simp_all [three])
    | (refine ⟨[c0], (), (), ?_⟩; · simp_all [three])
    | (refine ⟨[c1], (), (), ?_⟩; · simp_all [three])

/-- First-bit echo: every adapter with the forced leaf rows has at least 3 memories. -/
theorem three_le_of_firstBit (i : I) (T : Transducer Mem I Bool Unit Unit Bool Empty)
    (h00 : outAt T (T.init i) [c0, c0] = false) (h01 : outAt T (T.init i) [c0, c1] = false)
    (h10 : outAt T (T.init i) [c1, c0] = true) (h11 : outAt T (T.init i) [c1, c1] = true) :
    3 ≤ Fintype.card Mem :=
  CaseSplit.Certifies.le firstBitSplit (firstBit_certifies i) T ⟨h00, h01, h10, h11⟩

end Separation

end Minerva.Transition.Adapter

/-- info: 'Minerva.Transition.Adapter.Transducer.Congruence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Congruence

/-- info: 'Minerva.Transition.Adapter.Transducer.quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.quotient

/-- info: 'Minerva.Transition.Adapter.quotientRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.quotientRel

/-- info: 'Minerva.Transition.Adapter.quotientRel_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.quotientRel_iff

/-- info: 'Minerva.Transition.Adapter.quotientRel_start' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.quotientRel_start

/-- info: 'Minerva.Transition.Adapter.quotient_bisimulation' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.quotient_bisimulation

/-- info: 'Minerva.Transition.Adapter.mark_quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.mark_quotient

/-- info: 'Minerva.Transition.Adapter.Transducer.OneRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.OneRoot

/-- info: 'Minerva.Transition.Adapter.Transducer.OneRoot.quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.OneRoot.quotient

/-- info: 'Minerva.Transition.Adapter.Transducer.cut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.cut

/-- info: 'Minerva.Transition.Adapter.Transducer.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.run

/-- info: 'Minerva.Transition.Adapter.Transducer.out' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.out

/-- info: 'Minerva.Transition.Adapter.Transducer.run_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.run_append

/-- info: 'Minerva.Transition.Adapter.Transducer.Separates' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Separates

/-- info: 'Minerva.Transition.Adapter.Transducer.Separates.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Separates.injective

/-- info: 'Minerva.Transition.Adapter.Transducer.Separates.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Separates.card_le

/-- info: 'Minerva.Transition.Adapter.Transducer.Congruence.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Congruence.run

/-- info: 'Minerva.Transition.Adapter.Transducer.Separates.not_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Separates.not_rel

/-- info: 'Minerva.Transition.Adapter.Transducer.quotient_run' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.quotient_run

/-- info: 'Minerva.Transition.Adapter.Transducer.Separates.quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.Separates.quotient

/-- info: 'Minerva.Transition.Adapter.Transducer.separates_of_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.separates_of_lt

/-- info: 'Minerva.Transition.Adapter.Confined' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Confined

/-- info: 'Minerva.Transition.Adapter.Confined.inter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Confined.inter

/-- info: 'Minerva.Transition.Adapter.Confined.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Confined.mono

/-- info: 'Minerva.Transition.Adapter.Distinguished' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Distinguished

/-- info: 'Minerva.Transition.Adapter.SeparatedSet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SeparatedSet

/-- info: 'Minerva.Transition.Adapter.Distinguished.of_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Distinguished.of_confined

/-- info: 'Minerva.Transition.Adapter.SeparatedSet.separates' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SeparatedSet.separates

/-- info: 'Minerva.Transition.Adapter.SeparatedSet.run_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SeparatedSet.run_injective

/-- info: 'Minerva.Transition.Adapter.SeparatedSet.card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SeparatedSet.card_le

/-- info: 'Minerva.Transition.Adapter.SeparatedSet.card_le_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SeparatedSet.card_le_fin

/-- info: 'Minerva.Transition.Adapter.Plant.CutPath' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.CutPath

/-- info: 'Minerva.Transition.Adapter.Plant.Plain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.Plain

/-- info: 'Minerva.Transition.Adapter.Plant.Terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.Terminal

/-- info: 'Minerva.Transition.Adapter.reach_of_cutPath' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.reach_of_cutPath

/-- info: 'Minerva.Transition.Adapter.reach_of_plain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.reach_of_plain

/-- info: 'Minerva.Transition.Adapter.terminal_product' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.terminal_product

/-- info: 'Minerva.Transition.Adapter.reach_choose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.reach_choose

/-- info: 'Minerva.Transition.Adapter.confined_of_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.confined_of_marked

/-- info: 'Minerva.Transition.Adapter.confined_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.confined_of_open

/-- info: 'Minerva.Transition.Adapter.CaseSplit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.CaseSplit

/-- info: 'Minerva.Transition.Adapter.CaseSplit.Certifies' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.CaseSplit.Certifies

/-- info: 'Minerva.Transition.Adapter.CaseSplit.Certifies.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.CaseSplit.Certifies.le

/-- info: 'Minerva.Transition.Adapter.CaseSplit.card_le_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.CaseSplit.card_le_of_exact

/-- info: 'Minerva.Transition.Adapter.Separation.c0' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.c0

/-- info: 'Minerva.Transition.Adapter.Separation.c1' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.c1

/-- info: 'Minerva.Transition.Adapter.Separation.outAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.outAt

/-- info: 'Minerva.Transition.Adapter.Separation.words1111000' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.words1111000

/-- info: 'Minerva.Transition.Adapter.Separation.le_four_of_1111000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.le_four_of_1111000

/-- info: 'Minerva.Transition.Adapter.Separation.three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.three

/-- info: 'Minerva.Transition.Adapter.Separation.firstBitSplit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.firstBitSplit

/-- info: 'Minerva.Transition.Adapter.Separation.firstBit_certifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.firstBit_certifies

/-- info: 'Minerva.Transition.Adapter.Separation.three_le_of_firstBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Separation.three_le_of_firstBit

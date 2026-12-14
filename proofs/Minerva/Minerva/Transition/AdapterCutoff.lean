import Minerva.Transition.Adapter
import Mathlib.Computability.Halting

set_option autoImplicit false

/-!
# Memory cutoffs over the generic adapter model

 over the generic adapter model of `Minerva.Transition.Adapter`.

Definitions. An `Instance` holds H, C, the input predicate, the monitor of each anchor, and
the anchors. The adapter T is not part of it. `Instance.Valid` makes H well formed at each
anchor, `Instance.Lawful` makes C x T well formed at each anchor, and `Instance.Good` adds
`AdapterExact`. `Instance.ExactWithin k` and `Instance.FiniteExact` ask for a good adapter
over `Fin m`, with `m ≤ k` or with some `m`; `Transducer.mem` reads `m`.
`SufficientBound`, `SufficientCutoff`, and `SufficientCutoffOn` are the cutoff forms over
an index, over a size, and over a class. `NoComputableCutoff` and `NoComputableSizeCutoff`
say that no computable cutoff of that form exists. `HardShape` is the fragment of the hard
family: one anchor, no Observe and no Receipt rows, each Choose row alone at its state, a
uniform microstep bound, and finite reachable parts. `RepairA` holds the premises of the
Repair A argument. `Transducer.relabel` renames the memories along a bijection.

Proofs. `good_iff` applies Theorem V inside `Good`. `NoComputableCutoff.size` gives the
size form from the index form for each computable size, and `SufficientCutoffOn.range`
reads a class cutoff on the range of a family as a family cutoff. `SufficientCutoffOn.mono`
restricts a class cutoff to a subclass, and `NoComputableCutoff.on` gives the class form for
a class that contains the family. `RepairA.noComputableCutoff` is the Repair A assembly: a
computable sufficient bound decides the halting problem by bounded simulation, against
`ComputablePred.halting_problem`.

Stated, proof owed. `Instance.GoodRelabel`: a renaming of the memories keeps `Good`.

Evaluations. The module carries none.
-/

namespace Minerva.Transition.Adapter

open MinervaOrder.Spine OpenLanguage Exactness

universe uS uC uL uD uV uZ uU uR uI uM uM' uι

/-- One instance of the adapter question: H, C, the input predicate, the monitor of each
anchor, and the anchors. The adapter T is not part of it. -/
structure Instance (S : Type uS) (C : Type uC) (L : Type uL) (D : Type uD) (V : Type uV)
    (Z : Type uZ) (U : Type uU) (R : Type uR) (I : Type uI) where
  canonical : Canonical S L
  plant : Plant C L D V Z U R
  input : L → Prop
  legal : Anchor S C I → List L → L → Prop
  anchors : Set (Anchor S C I)

variable {S : Type uS} {C : Type uC} {L : Type uL} {D : Type uD} {V : Type uV} {Z : Type uZ}
  {U : Type uU} {R : Type uR} {I : Type uI} {Mem : Type uM}

/-- T with its memories renamed along `e`: each update reads the old name of a memory and
returns the new name of the next memory. -/
def Transducer.relabel {Mem' : Type uM'} (T : Transducer Mem I D V Z U R) (e : Mem ≃ Mem') :
    Transducer Mem' I D V Z U R where
  init i := e (T.init i)
  observe m d := e (T.observe (e.symm m) d)
  choose m v z := ((T.choose (e.symm m) v z).1, e (T.choose (e.symm m) v z).2)
  receipt m r := e (T.receipt (e.symm m) r)

namespace Instance

variable (A : Instance S C L D V Z U R I)

/-- H is well formed at every anchor under its monitor. -/
def Valid : Prop :=
  ∀ a ∈ A.anchors, (A.canonical.system A.input).WellFormed (A.legal a) a.canonical

/-- C x T is well formed at every anchor under the monitor of that anchor. -/
def Lawful (T : Transducer Mem I D V Z U R) : Prop :=
  ∀ a ∈ A.anchors, (product A.input A.plant T).WellFormed (A.legal a) (a.start T)

/-- `Good A T`: the instance is valid, T is lawful, and T makes C exact. -/
def Good (T : Transducer Mem I D V Z U R) : Prop :=
  A.Valid ∧ A.Lawful T ∧ AdapterExact A.legal A.input A.canonical A.plant T A.anchors

/-- Some good adapter has at most `k` memories. -/
def ExactWithin (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ T : Transducer (Fin m) I D V Z U R, A.Good T

/-- Some good adapter has finitely many memories. The carrier is `Fin m`. -/
def FiniteExact : Prop :=
  ∃ m, ∃ T : Transducer (Fin m) I D V Z U R, A.Good T

/-- A renaming of the memories keeps `Good` (stated, proof owed). Hypotheses: `A.Good T`
and a bijection `e` of the memories. The map that keeps the plant state and renames the
memory along `e` is the intended bisimulation of C x T and C x `T.relabel e`. With
`Finite.equivFin`, the statement shows that the carrier `Fin m` loses no generality. -/
def GoodRelabel : Prop :=
  ∀ (M₁ : Type uM) (M₂ : Type uM') (T : Transducer M₁ I D V Z U R) (e : M₁ ≃ M₂),
    A.Good T → A.Good (T.relabel e)

variable {A}

/-- Theorem V inside `Good`: exactness is open and marked language equality at each anchor. -/
theorem good_iff [Nonempty L] {T : Transducer Mem I D V Z U R} :
    A.Good T ↔ A.Valid ∧ A.Lawful T ∧ ∀ a ∈ A.anchors,
      OpenLanguagesEqual (A.canonical.system A.input) a.canonical
          (product A.input A.plant T) (a.start T) ∧
        MarkedLanguagesEqual (A.canonical.system A.input) a.canonical
          (product A.input A.plant T) (a.start T) :=
  ⟨fun ⟨hv, hl, he⟩ => ⟨hv, hl, (adapterExact_iff hv hl).mp he⟩,
    fun ⟨hv, hl, he⟩ => ⟨hv, hl, (adapterExact_iff hv hl).mpr he⟩⟩

/-- A finite exact adapter has some memory bound. -/
theorem finiteExact_iff : A.FiniteExact ↔ ∃ k, A.ExactWithin k :=
  ⟨fun ⟨m, T, h⟩ => ⟨m, m, le_rfl, T, h⟩, fun ⟨_, m, _, T, h⟩ => ⟨m, T, h⟩⟩

/-- A larger bound keeps a witness. -/
theorem ExactWithin.mono {k k' : ℕ} (h : A.ExactWithin k) (hk : k ≤ k') : A.ExactWithin k' :=
  let ⟨m, hm, T, hT⟩ := h
  ⟨m, hm.trans hk, T, hT⟩

end Instance

/-- The memory count of a transducer over `Fin m`. -/
def Transducer.mem {m : ℕ} (_ : Transducer (Fin m) I D V Z U R) : ℕ := m

variable {ι : Type uι}

/-- `f i` memories suffice for instance `i` when some finite exact adapter exists. -/
def SufficientBound (hard : ι → Instance S C L D V Z U R I) (f : ι → ℕ) : Prop :=
  ∀ i, (hard i).FiniteExact → (hard i).ExactWithin (f i)

/-- A bound `B` on the memories by the size of an instance suffices for every instance of
the family that has a finite exact adapter. -/
def SufficientCutoff (hard : ι → Instance S C L D V Z U R I) (size : ι → ℕ) (B : ℕ → ℕ) :
    Prop :=
  ∀ n i, size i ≤ n → (hard i).FiniteExact → (hard i).ExactWithin (B n)

/-- The class form of `SufficientCutoff`, with a size of each instance. -/
def SufficientCutoffOn (K : Set (Instance S C L D V Z U R I))
    (size : Instance S C L D V Z U R I → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n A, A ∈ K → size A ≤ n → A.FiniteExact → A.ExactWithin (B n)

/-- Theorem N over an indexed family: no computable bound on the index suffices. -/
def NoComputableCutoff [Primcodable ι] (hard : ι → Instance S C L D V Z U R I) : Prop :=
  ¬ ∃ f : ι → ℕ, Computable f ∧ SufficientBound hard f

/-- Theorem N over a size: no computable bound on the size suffices. -/
def NoComputableSizeCutoff (hard : ι → Instance S C L D V Z U R I) (size : ι → ℕ) : Prop :=
  ¬ ∃ B : ℕ → ℕ, Computable B ∧ SufficientCutoff hard size B

/-- A cutoff on sizes gives a bound on indices. -/
theorem SufficientCutoff.bound {hard : ι → Instance S C L D V Z U R I} {size : ι → ℕ}
    {B : ℕ → ℕ} (h : SufficientCutoff hard size B) : SufficientBound hard fun i => B (size i) :=
  fun i hi => h (size i) i le_rfl hi

/-- A class cutoff on the range of a family is a family cutoff. -/
theorem SufficientCutoffOn.range {hard : ι → Instance S C L D V Z U R I}
    {size : Instance S C L D V Z U R I → ℕ} {B : ℕ → ℕ}
    (h : SufficientCutoffOn (Set.range hard) size B) :
    SufficientCutoff hard (fun i => size (hard i)) B :=
  fun n i hn hi => h n (hard i) ⟨i, rfl⟩ hn hi

/-- The index form gives the size form for every computable size. -/
theorem NoComputableCutoff.size [Primcodable ι] {hard : ι → Instance S C L D V Z U R I}
    (h : NoComputableCutoff hard) {size : ι → ℕ} (hs : Computable size) :
    NoComputableSizeCutoff hard size :=
  fun ⟨B, hB, hc⟩ => h ⟨fun i => B (size i), hB.comp hs, hc.bound⟩

/-- A class cutoff restricts to every subclass. -/
theorem SufficientCutoffOn.mono {K K' : Set (Instance S C L D V Z U R I)}
    {size : Instance S C L D V Z U R I → ℕ} {B : ℕ → ℕ} (h : SufficientCutoffOn K size B)
    (hK : K' ⊆ K) : SufficientCutoffOn K' size B :=
  fun n A hA => h n A (hK hA)

/-- Theorem N over a class. When every instance of a family lies in `K`, no computable
bound on a size suffices over `K`. Hypotheses: `NoComputableCutoff hard`, and the size is
computable along the family. -/
theorem NoComputableCutoff.on [Primcodable ι] {hard : ι → Instance S C L D V Z U R I}
    (h : NoComputableCutoff hard) {K : Set (Instance S C L D V Z U R I)} (hK : ∀ i, hard i ∈ K)
    {size : Instance S C L D V Z U R I → ℕ} (hs : Computable fun i => size (hard i)) :
    ¬ ∃ B : ℕ → ℕ, Computable B ∧ SufficientCutoffOn K size B :=
  fun ⟨B, hB, hc⟩ => h.size hs ⟨B, hB, (hc.mono (Set.range_subset_iff.mpr hK)).range⟩

/-! ## The fragment -/

/-- A non-Letter row of C: Silent, Observe, a Choose target, or Receipt. -/
def Plant.NonLetter (P : Plant C L D V Z U R) (c c' : C) : Prop :=
  P.silent c c' ∨ (∃ d, P.observe c d c') ∨ (∃ v z ts u, P.choose c v z ts ∧ c' = ts u) ∨
    ∃ r, P.receipt c r c'

/-- A row of C of any kind, with every Choose target. -/
def Plant.Step (P : Plant C L D V Z U R) (c c' : C) : Prop :=
  (∃ a, P.letter c a c') ∨ P.NonLetter c c'

/-- No chain of `K + 1` non-Letter rows: at most `K` microsteps between two letters. -/
def Plant.MicrostepsBounded (P : Plant C L D V Z U R) (K : ℕ) : Prop :=
  ∀ f : ℕ → C, ¬ ∀ i ≤ K, P.NonLetter (f i) (f (i + 1))

/-- A Choose row is the only row of its state. -/
def Plant.ChooseAlone (P : Plant C L D V Z U R) : Prop :=
  ∀ c v z ts, P.choose c v z ts →
    (∀ a c', ¬ P.letter c a c') ∧ (∀ c', ¬ P.silent c c') ∧ (∀ d c', ¬ P.observe c d c') ∧
      (∀ r c', ¬ P.receipt c r c') ∧ ∀ v' z' ts', P.choose c v' z' ts' → v' = v ∧ z' = z ∧ ts' = ts

/-- The fragment of the hard family over the generic model. `K` is the uniform microstep
bound. -/
structure HardShape (A : Instance S C L D V Z U R I) (K : ℕ) : Prop where
  valid : A.Valid
  lawful : ∀ m (T : Transducer (Fin m) I D V Z U R), A.Lawful T
  one_anchor : ∃ a, A.anchors = {a}
  no_deliveries : ∀ c d c', ¬ A.plant.observe c d c'
  no_receipts : ∀ c r c', ¬ A.plant.receipt c r c'
  choose_alone : A.plant.ChooseAlone
  microsteps : A.plant.MicrostepsBounded K
  finite_canonical : ∀ a ∈ A.anchors,
    {s | ∃ w, (A.canonical.system A.input).Reach a.canonical w s}.Finite
  finite_candidate : ∀ a ∈ A.anchors, {c | Relation.ReflTransGen A.plant.Step a.candidate c}.Finite

/-- The premises of Repair A: an undecidable halting predicate with first-halt times, a
computable bounded clock, a finite exact adapter at each first halt, and the lower bound
`t + 1 ≤ m + δ` on every good adapter. -/
structure RepairA [Primcodable ι] (hard : ι → Instance S C L D V Z U R I) (δ : ℕ) where
  halts : ι → Prop
  undecidable : ¬ ComputablePred halts
  firstHalt : ι → ℕ → Prop
  halts_iff : ∀ i, halts i ↔ ∃ t, firstHalt i t
  within : ι → ℕ → Bool
  within_computable : Computable₂ within
  within_spec : ∀ i k, within i k = true ↔ ∃ t ≤ k, firstHalt i t
  witness : ∀ i t, firstHalt i t → (hard i).FiniteExact
  lower : ∀ i t m (T : Transducer (Fin m) I D V Z U R), firstHalt i t → (hard i).Good T →
    t + 1 ≤ m + δ

/-- Repair A: a computable sufficient bound would decide halting by bounded simulation. -/
theorem RepairA.noComputableCutoff [Primcodable ι] {hard : ι → Instance S C L D V Z U R I}
    {δ : ℕ} (h : RepairA hard δ) : NoComputableCutoff hard := by
  rintro ⟨f, hf, hs⟩
  apply h.undecidable
  refine ComputablePred.computable_iff.mpr ⟨fun i => h.within i (f i + δ), ?_, ?_⟩
  · exact h.within_computable.comp Computable.id
      (Primrec.nat_add.to_comp.comp hf (Computable.const δ))
  · funext i
    apply propext
    constructor
    · intro hi
      obtain ⟨t, ht⟩ := (h.halts_iff i).mp hi
      obtain ⟨m, hm, T, hT⟩ := hs i (h.witness i t ht)
      have hl := h.lower i t m T ht hT
      exact (h.within_spec i _).mpr ⟨t, by omega, ht⟩
    · intro hi
      obtain ⟨t, -, ht⟩ := (h.within_spec i _).mp hi
      exact (h.halts_iff i).mpr ⟨t, ht⟩

end Minerva.Transition.Adapter

/-- info: 'Minerva.Transition.Adapter.Instance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance

/-- info: 'Minerva.Transition.Adapter.Transducer.relabel' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.relabel

/-- info: 'Minerva.Transition.Adapter.Instance.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.Valid

/-- info: 'Minerva.Transition.Adapter.Instance.Lawful' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.Lawful

/-- info: 'Minerva.Transition.Adapter.Instance.Good' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.Good

/-- info: 'Minerva.Transition.Adapter.Instance.ExactWithin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.ExactWithin

/-- info: 'Minerva.Transition.Adapter.Instance.FiniteExact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.FiniteExact

/-- info: 'Minerva.Transition.Adapter.Instance.GoodRelabel' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.GoodRelabel

/-- info: 'Minerva.Transition.Adapter.Instance.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.good_iff

/-- info: 'Minerva.Transition.Adapter.Instance.finiteExact_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.finiteExact_iff

/-- info: 'Minerva.Transition.Adapter.Instance.ExactWithin.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Instance.ExactWithin.mono

/-- info: 'Minerva.Transition.Adapter.Transducer.mem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer.mem

/-- info: 'Minerva.Transition.Adapter.SufficientBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientBound

/-- info: 'Minerva.Transition.Adapter.SufficientCutoff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientCutoff

/-- info: 'Minerva.Transition.Adapter.SufficientCutoffOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientCutoffOn

/-- info: 'Minerva.Transition.Adapter.NoComputableCutoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.NoComputableCutoff

/-- info: 'Minerva.Transition.Adapter.NoComputableSizeCutoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.NoComputableSizeCutoff

/-- info: 'Minerva.Transition.Adapter.SufficientCutoff.bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientCutoff.bound

/-- info: 'Minerva.Transition.Adapter.SufficientCutoffOn.range' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientCutoffOn.range

/-- info: 'Minerva.Transition.Adapter.NoComputableCutoff.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.NoComputableCutoff.size

/-- info: 'Minerva.Transition.Adapter.SufficientCutoffOn.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.SufficientCutoffOn.mono

/-- info: 'Minerva.Transition.Adapter.NoComputableCutoff.on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.NoComputableCutoff.on

/-- info: 'Minerva.Transition.Adapter.Plant.NonLetter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.NonLetter

/-- info: 'Minerva.Transition.Adapter.Plant.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.Step

/-- info: 'Minerva.Transition.Adapter.Plant.MicrostepsBounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.MicrostepsBounded

/-- info: 'Minerva.Transition.Adapter.Plant.ChooseAlone' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant.ChooseAlone

/-- info: 'Minerva.Transition.Adapter.HardShape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.HardShape

/-- info: 'Minerva.Transition.Adapter.RepairA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.RepairA

/-- info: 'Minerva.Transition.Adapter.RepairA.noComputableCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.RepairA.noComputableCutoff

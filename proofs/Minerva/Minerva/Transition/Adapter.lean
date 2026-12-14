import Minerva.Transition.Exactness

set_option autoImplicit false

/-!
# The adapter model

A canonical plant H has letter and silent rows. A candidate plant C also has the three
adapter rows: Observe reads a delivery, Choose reads a predeadline view and a private
value and has one target per encoding, and Receipt reads a receipt after commit. A
deterministic transducer T has an initial memory per initial view and three update
tables. The product C x T is a `System` over `C × Mem`: Letter and Silent rows keep the
memory, and Observe, Choose, and Receipt rows move it through T. Each state carries the
mark of its plant state.

`AdapterExact` asks for `Exact` at every anchor, with a monitor per anchor.
`adapterExact_iff` applies Theorem V at each anchor. The model is generic in all
domains; it fixes no table encoding or size bound.
-/

namespace Minerva.Transition.Adapter

open MinervaOrder.Spine OpenLanguage Exactness

universe uS uC uL uD uV uZ uU uR uI uM

/-- The endpoint marks. -/
inductive Mark
  | Success
  | Deadlock
  | BlockedPending

/-- A canonical plant: letter rows, silent rows, and the mark of each state. -/
structure Canonical (S : Type uS) (L : Type uL) where
  letter : S → L → S → Prop
  silent : S → S → Prop
  mark : S → Option Mark

/-- A candidate plant over deliveries `D`, views `V`, private values `Z`, encodings `U`,
and receipts `R`. A Choose row has one target per encoding. -/
structure Plant (C : Type uC) (L : Type uL) (D : Type uD) (V : Type uV) (Z : Type uZ)
    (U : Type uU) (R : Type uR) where
  letter : C → L → C → Prop
  silent : C → C → Prop
  observe : C → D → C → Prop
  choose : C → V → Z → (U → C) → Prop
  receipt : C → R → C → Prop
  mark : C → Option Mark

/-- A deterministic transducer over memories `Mem` and initial views `I`. `choose` reads
the memory, the view, and the private value, and returns an encoding and the next
memory. -/
structure Transducer (Mem : Type uM) (I : Type uI) (D : Type uD) (V : Type uV) (Z : Type uZ)
    (U : Type uU) (R : Type uR) where
  init : I → Mem
  observe : Mem → D → Mem
  choose : Mem → V → Z → U × Mem
  receipt : Mem → R → Mem

/-- One supported start: a state of each plant and the initial view of T. -/
structure Anchor (S : Type uS) (C : Type uC) (I : Type uI) where
  canonical : S
  candidate : C
  initialView : I

variable {S : Type uS} {C : Type uC} {L : Type uL} {D : Type uD} {V : Type uV} {Z : Type uZ}
  {U : Type uU} {R : Type uR} {I : Type uI} {Mem : Type uM}

/-- H as a system. `input` names the external inputs among the letters. -/
def Canonical.system (input : L → Prop) (H : Canonical S L) : System S L Mark where
  lts := ⟨fun p l q => match l with
    | none => H.silent p q
    | some a => H.letter p a q⟩
  input := input
  mark := H.mark

/-- A non-Letter step of C x T: Silent keeps the memory; Observe, Choose, and Receipt move
it through T. -/
def silentProduct (P : Plant C L D V Z U R) (T : Transducer Mem I D V Z U R)
    (p q : C × Mem) : Prop :=
  (P.silent p.1 q.1 ∧ q.2 = p.2) ∨
    (∃ d, P.observe p.1 d q.1 ∧ q.2 = T.observe p.2 d) ∨
    (∃ v z ts, P.choose p.1 v z ts ∧ q.1 = ts (T.choose p.2 v z).1 ∧
      q.2 = (T.choose p.2 v z).2) ∨
    (∃ r, P.receipt p.1 r q.1 ∧ q.2 = T.receipt p.2 r)

/-- C x T as a system: Letter rows keep the memory, and each state has the mark of its
plant state. -/
def product (input : L → Prop) (P : Plant C L D V Z U R) (T : Transducer Mem I D V Z U R) :
    System (C × Mem) L Mark where
  lts := ⟨fun p l q => match l with
    | none => silentProduct P T p q
    | some a => P.letter p.1 a q.1 ∧ q.2 = p.2⟩
  input := input
  mark p := P.mark p.1

/-- The start of C x T at an anchor: its candidate state and the initial memory of its
view. -/
def Anchor.start (T : Transducer Mem I D V Z U R) (a : Anchor S C I) : C × Mem :=
  (a.candidate, T.init a.initialView)

/-- T makes C exact against H: at every anchor, under its monitor, H and C x T have the
same outcomes under every context. -/
def AdapterExact (legal : Anchor S C I → List L → L → Prop) (input : L → Prop)
    (H : Canonical S L) (P : Plant C L D V Z U R) (T : Transducer Mem I D V Z U R)
    (anchors : Set (Anchor S C I)) : Prop :=
  ∀ a ∈ anchors, Exact (legal a) (H.system input) a.canonical (product input P T) (a.start T)

/-- Theorem V at every anchor: when both sides are well formed at each anchor, T makes C
exact if and only if, at each anchor, the open languages and the marked languages of H
and C x T agree. -/
theorem adapterExact_iff [Nonempty L] {legal : Anchor S C I → List L → L → Prop}
    {input : L → Prop} {H : Canonical S L} {P : Plant C L D V Z U R}
    {T : Transducer Mem I D V Z U R} {anchors : Set (Anchor S C I)}
    (hH : ∀ a ∈ anchors, (H.system input).WellFormed (legal a) a.canonical)
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T)) :
    AdapterExact legal input H P T anchors ↔ ∀ a ∈ anchors,
      OpenLanguagesEqual (H.system input) a.canonical (product input P T) (a.start T) ∧
        MarkedLanguagesEqual (H.system input) a.canonical (product input P T) (a.start T) :=
  forall₂_congr fun a ha => exact_iff (hH a ha) (hC a ha) fun _ => Iff.rfl

end Minerva.Transition.Adapter

/-- info: 'Minerva.Transition.Adapter.Mark' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Mark

/-- info: 'Minerva.Transition.Adapter.Canonical' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Canonical

/-- info: 'Minerva.Transition.Adapter.Plant' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Plant

/-- info: 'Minerva.Transition.Adapter.Transducer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Transducer

/-- info: 'Minerva.Transition.Adapter.Anchor' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Anchor

/-- info: 'Minerva.Transition.Adapter.Canonical.system' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Canonical.system

/-- info: 'Minerva.Transition.Adapter.silentProduct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.silentProduct

/-- info: 'Minerva.Transition.Adapter.product' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.product

/-- info: 'Minerva.Transition.Adapter.Anchor.start' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Anchor.start

/-- info: 'Minerva.Transition.Adapter.AdapterExact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.AdapterExact

/-- info: 'Minerva.Transition.Adapter.adapterExact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.adapterExact_iff

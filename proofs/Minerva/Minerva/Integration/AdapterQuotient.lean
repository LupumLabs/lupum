import Minerva.Transition.AdapterQuotient
import Minerva.Integration.OpenLanguageSpine

set_option autoImplicit false

/-! T7, the language and exactness consequences. The relation `quotientRel` of
`Minerva.Transition.AdapterQuotient` is a bisimulation of C x T and C x T/s that keeps
marks. Thus at each anchor the two products have the same open language
(`openLanguagesEqual_quotient`) and the same marked languages
(`markedLanguagesEqual_quotient`). Well-formedness, the premise of Theorem V, moves from
C x T to C x T/s (`wellFormed_quotient`); finite branching moves because the relation is
the graph of a function. Then `exact_of_languages` makes the two products exact against
each other (`exact_quotient`), and `Exact` composes: when C x T is well formed at each
anchor, T makes C exact against H if and only if T/s does (`adapterExact_quotient_iff`).
The only premise is well-formedness of C x T. There is no premise on H or on C x T/s, and
no nonempty alphabet. The module states no minimality: it does not make T/s a smallest
exact adapter, and another encoding policy can need fewer memories. -/

namespace Minerva.Integration.AdapterQuotient

open MinervaOrder.Spine Minerva.Transition.OpenLanguage Minerva.Transition.Exactness
  Minerva.Transition.Adapter Minerva.Integration.OpenLanguageSpine

universe uS uC uL uD uV uZ uU uR uI uM u₁ u₂ u₃ u₄ u₅

variable {S : Type uS} {C : Type uC} {L : Type uL} {D : Type uD} {V : Type uV} {Z : Type uZ}
  {U : Type uU} {R : Type uR} {I : Type uI} {Mem : Type uM}

/-- `Exact` composes. -/
private theorem exact_trans {A : Type u₁} {M : Type u₂} {X₁ : Type u₃} {X₂ : Type u₄}
    {X₃ : Type u₅} {legal : List A → A → Prop} {X : System X₁ A M} {Y : System X₂ A M}
    {W : System X₃ A M} {x : X₁} {y : X₂} {w : X₃} (h₁ : Exact legal X x Y y)
    (h₂ : Exact legal Y y W w) : Exact legal X x W w := fun κ =>
  ⟨fun v o => ((h₁ κ).1 v o).trans ((h₂ κ).1 v o), fun ω => ((h₁ κ).2 ω).trans ((h₂ κ).2 ω)⟩

/-- `Exact` is symmetric. -/
private theorem exact_symm {A : Type u₁} {M : Type u₂} {X₁ : Type u₃} {X₂ : Type u₄}
    {legal : List A → A → Prop} {X : System X₁ A M} {Y : System X₂ A M} {x : X₁} {y : X₂}
    (h : Exact legal X x Y y) : Exact legal Y y X x := fun κ =>
  ⟨fun v o => ((h κ).1 v o).symm, fun ω => ((h κ).2 ω).symm⟩

/-- At an anchor, C x T and C x T/s have the same open language. -/
theorem openLanguagesEqual_quotient (input : L → Prop) (P : Plant C L D V Z U R)
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    (a : Anchor S C I) :
    OpenLanguagesEqual (product input P T) (a.start T) (product input P (T.quotient s hs))
      (a.start (T.quotient s hs)) :=
  openLanguagesEqual_of_bisimilar
    ⟨quotientRel s, quotient_bisimulation input P hs, quotientRel_start hs a⟩

/-- At an anchor, C x T and C x T/s have the same marked languages. -/
theorem markedLanguagesEqual_quotient (input : L → Prop) (P : Plant C L D V Z U R)
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    (a : Anchor S C I) :
    MarkedLanguagesEqual (product input P T) (a.start T) (product input P (T.quotient s hs))
      (a.start (T.quotient s hs)) :=
  markedLanguagesEqual_of_bisimulation (quotient_bisimulation input P hs)
    (fun _ _ h => mark_quotient input P hs h) (quotientRel_start hs a)

/-- Well-formedness moves from C x T to C x T/s: when C x T is well formed at an anchor,
C x T/s is well formed there. -/
theorem wellFormed_quotient {input : L → Prop} {P : Plant C L D V Z U R}
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    {legal : List L → L → Prop} {a : Anchor S C I}
    (h : (product input P T).WellFormed legal (a.start T)) :
    (product input P (T.quotient s hs)).WellFormed legal (a.start (T.quotient s hs)) :=
  wellFormed_of_bisimulation (quotient_bisimulation input P hs) (fun _ => Iff.rfl)
    (fun _ _ hr hm => mark_quotient input P hs hr ▸ hm) (quotientRel_start hs a) h
    (finiteBranching_of_bisimulation (quotient_bisimulation input P hs)
      (fun p => (p.1, Quotient.mk s p.2)) (fun _ _ hr => quotientRel_iff.mp hr)
      (quotientRel_start hs a) h.branching)

/-- When C x T is well formed at an anchor, C x T and C x T/s are exact against each other
there: under every context over `legal`, they have the same finite and the same infinite
outcomes. -/
theorem exact_quotient {input : L → Prop} {P : Plant C L D V Z U R}
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    {legal : List L → L → Prop} {a : Anchor S C I}
    (h : (product input P T).WellFormed legal (a.start T)) :
    Exact legal (product input P T) (a.start T) (product input P (T.quotient s hs))
      (a.start (T.quotient s hs)) :=
  exact_of_languages h (wellFormed_quotient hs h) (fun _ => Iff.rfl)
    (openLanguagesEqual_quotient input P hs a) (markedLanguagesEqual_quotient input P hs a)

/-- T7: when C x T is well formed at each anchor, T makes C exact against H if and only if
T/s does. There is no premise on H or on C x T/s. -/
theorem adapterExact_quotient_iff {legal : Anchor S C I → List L → L → Prop}
    {input : L → Prop} {H : Canonical S L} {P : Plant C L D V Z U R}
    {T : Transducer Mem I D V Z U R} {s : Setoid Mem} (hs : T.Congruence s)
    {anchors : Set (Anchor S C I)}
    (hC : ∀ a ∈ anchors, (product input P T).WellFormed (legal a) (a.start T)) :
    AdapterExact legal input H P T anchors ↔
      AdapterExact legal input H P (T.quotient s hs) anchors :=
  forall₂_congr fun a ha =>
    ⟨fun h => exact_trans h (exact_quotient hs (hC a ha)),
      fun h => exact_trans h (exact_symm (exact_quotient hs (hC a ha)))⟩

end Minerva.Integration.AdapterQuotient

/-- info: 'Minerva.Integration.AdapterQuotient.openLanguagesEqual_quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.AdapterQuotient.openLanguagesEqual_quotient

/-- info: 'Minerva.Integration.AdapterQuotient.markedLanguagesEqual_quotient' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.AdapterQuotient.markedLanguagesEqual_quotient

/-- info: 'Minerva.Integration.AdapterQuotient.wellFormed_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.AdapterQuotient.wellFormed_quotient

/-- info: 'Minerva.Integration.AdapterQuotient.exact_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.AdapterQuotient.exact_quotient

/-- info: 'Minerva.Integration.AdapterQuotient.adapterExact_quotient_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.AdapterQuotient.adapterExact_quotient_iff

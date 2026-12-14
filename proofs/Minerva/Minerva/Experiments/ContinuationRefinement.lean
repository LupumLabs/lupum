import MinervaOrder.ResidualReindexing

/-! Stable refinement of observations. The history order and exact step relation
each have a back obligation at the supplied cut. -/

namespace Minerva.Experiments.ContinuationRefinement

open MinervaOrder.ResidualReindexing (UpLift)

variable {S Q L : Type*} [Preorder S] [Setoid S]

abbrev Classes (S : Type*) [Setoid S] := Quotient (inferInstance : Setoid S)

def classOf (s : S) : Classes S := Quotient.mk _ s

def ProjectedLe (a b : Classes S) : Prop :=
  ∃ s t : S, classOf s = a ∧ classOf t = b ∧ s ≤ t

def ExtensionBack (S : Type*) [Preorder S] [Setoid S] : Prop :=
  ∀ ⦃s r t : S⦄, s ≈ r → s ≤ t → ∃ u : S, r ≤ u ∧ t ≈ u

theorem extensionBack_iff :
    ExtensionBack S ↔ ∀ (r : S) (b : Classes S), ProjectedLe (classOf r) b →
      ∃ u : S, r ≤ u ∧ classOf u = b := by
  constructor
  · rintro back r b ⟨s, t, sr, tb, st⟩
    obtain ⟨u, ru, tu⟩ := back (Quotient.exact sr) st
    exact ⟨u, ru, (Quotient.sound tu).symm.trans tb⟩
  · intro back s r t sr st
    obtain ⟨u, ru, ut⟩ := back r (classOf t) ⟨s, t, Quotient.sound sr, rfl, st⟩
    exact ⟨u, ru, Quotient.exact ut.symm⟩

/-- Projected extension is transitive when old extensions transport to equivalent cuts. -/
@[reducible] def projectedOrder (back : ExtensionBack S) : Preorder (Classes S) where
  le := ProjectedLe
  le_refl a := Quotient.inductionOn a fun s => ⟨s, s, rfl, rfl, le_rfl⟩
  le_trans a b c := by
    rintro ⟨s, t, sa, tb, st⟩ bc
    rw [← tb] at bc
    obtain ⟨u, tu, uc⟩ := extensionBack_iff.mp back t c bc
    exact ⟨s, u, sa, uc, st.trans tu⟩

def projection (back : ExtensionBack S) :
    letI : Preorder (Classes S) := projectedOrder back
    S →o Classes S :=
  letI : Preorder (Classes S) := projectedOrder back
  ⟨classOf, fun _ _ h => ⟨_, _, rfl, rfl, h⟩⟩

theorem projection_upLift (back : ExtensionBack S) :
    letI : Preorder (Classes S) := projectedOrder back
    UpLift (projection back) := by
  intro r b h
  exact extensionBack_iff.mp back r b h

variable [Preorder Q]

def descendObservation (back : ExtensionBack S) (f : S →o Q)
    (respects : ∀ ⦃s t : S⦄, s ≈ t → f s = f t) :
    letI : Preorder (Classes S) := projectedOrder back
    Classes S →o Q :=
  letI : Preorder (Classes S) := projectedOrder back
  ⟨Quotient.lift f (fun _ _ h => respects h), by
    intro a b
    change ProjectedLe a b → _
    rintro ⟨s, t, rfl, rfl, st⟩
    exact f.monotone st⟩

theorem observation_factor (back : ExtensionBack S) (f : S →o Q)
    (respects : ∀ ⦃s t : S⦄, s ≈ t → f s = f t) (s : S) :
    descendObservation back f respects (classOf s) = f s := rfl

/-- The original observation factors through the refinement on the same source region. -/
theorem descend_upLift (back : ExtensionBack S) {f : S →o Q} (lifts : UpLift f)
    (respects : ∀ ⦃s t : S⦄, s ≈ t → f s = f t) :
    letI : Preorder (Classes S) := projectedOrder back
    UpLift (descendObservation back f respects) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ s =>
    intro q above
    obtain ⟨t, st, hit⟩ := lifts (p := s) above
    exact ⟨classOf t, ⟨s, t, rfl, rfl, st⟩, hit⟩

def ProjectedStep (step : S → L → S → Prop) (a : Classes S) (label : L) (b : Classes S) : Prop :=
  ∃ s t : S, classOf s = a ∧ classOf t = b ∧ step s label t

def StepBack (step : S → L → S → Prop) : Prop :=
  ∀ ⦃s r t : S⦄ ⦃label : L⦄, s ≈ r → step s label t → ∃ u : S, step r label u ∧ t ≈ u

omit [Preorder S] in
theorem stepBack_iff (step : S → L → S → Prop) :
    StepBack step ↔ ∀ (r : S) (label : L) (b : Classes S),
      ProjectedStep step (classOf r) label b →
      ∃ u : S, step r label u ∧ classOf u = b := by
  constructor
  · rintro back r label b ⟨s, t, sr, tb, hit⟩
    obtain ⟨u, hu, tu⟩ := back (Quotient.exact sr) hit
    exact ⟨u, hu, (Quotient.sound tu).symm.trans tb⟩
  · intro back s r t label sr hit
    obtain ⟨u, hu, ut⟩ := back r label (classOf t) ⟨s, t, Quotient.sound sr, rfl, hit⟩
    exact ⟨u, hu, Quotient.exact ut.symm⟩

namespace HiddenExtension

inductive Cut
  | ready
  | other
  | extended
  deriving DecidableEq

instance : Preorder Cut where
  le s t := s = t ∨ (s = .ready ∧ t = .extended)
  le_refl _ := Or.inl rfl
  le_trans s t u := by
    rintro (rfl | ⟨rfl, rfl⟩) next
    · exact next
    · exact next.elim (fun eq => Or.inr ⟨rfl, eq.symm⟩) (fun h => by cases h.1)

def colour : Cut → Bool
  | .extended => true
  | _ => false

def observational : Cut →o Fin 1 where
  toFun _ := 0
  monotone' := fun _ _ _ => le_rfl

instance : Setoid Cut where
  r s t := colour s = colour t
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def visible (s : Cut) (_ : Unit) (t : Cut) : Prop := s = t

/-- Both cuts allow the same visible step. The hidden history extension from one
cut cannot be transported to the other. -/
theorem visible_back_without_extension_back :
    UpLift observational ∧ StepBack visible ∧ ¬ ExtensionBack Cut := by
  refine ⟨?_, ?_, ?_⟩
  · intro s q _
    exact ⟨s, le_rfl, (Fin.eq_zero q).symm⟩
  · intro s r t _ sr same
    exact ⟨r, rfl, same ▸ sr⟩
  · intro back
    have shared : (Cut.ready : Cut) ≈ Cut.other := rfl
    have forward : Cut.ready ≤ Cut.extended := Or.inr ⟨rfl, rfl⟩
    obtain ⟨u, above, same⟩ := back shared forward
    rcases above with rfl | ⟨impossible, _⟩
    · change true = false at same
      cases same
    · cases impossible

end HiddenExtension
end Minerva.Experiments.ContinuationRefinement

/-- info: 'Minerva.Experiments.ContinuationRefinement.extensionBack_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.extensionBack_iff

/-- info: 'Minerva.Experiments.ContinuationRefinement.projectedOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.projectedOrder

/-- info: 'Minerva.Experiments.ContinuationRefinement.projection_upLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.projection_upLift

/-- info: 'Minerva.Experiments.ContinuationRefinement.descend_upLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.descend_upLift

/-- info: 'Minerva.Experiments.ContinuationRefinement.stepBack_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.stepBack_iff

/-- info: 'Minerva.Experiments.ContinuationRefinement.HiddenExtension.visible_back_without_extension_back' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.HiddenExtension.visible_back_without_extension_back

/-- info: 'Minerva.Experiments.ContinuationRefinement.observation_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ContinuationRefinement.observation_factor

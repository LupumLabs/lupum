import MinervaOrder.FutureEvidenceBaseExtension
import MinervaOrder.FutureEvidenceFreeTransport

/-!
# Transport choices are observable

The one-world model separates lawful Boolean restrictions with the same
carrier. Exact pullback preserves the chosen maps when profile maps collapse.
-/

namespace MinervaOrder.FutureEvidence.TransportChoice

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

abbrev World := Discrete PUnit
abbrev Values : World ⥤ Type := (Functor.const World).obj Bool
abbrev Tail : (FutureEvidence.diagram Values).Elements ⥤ Type :=
  CategoryOfElements.π (FutureEvidence.diagram Values) ⋙ (Functor.const World).obj Bool

private theorem elements_eq {D : World ⥤ Type} {x y : D.Elements} (f : x ⟶ y) : x = y := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  have same : c = d := IsDiscrete.eq_of_hom f.val
  subst d
  have arrow : f.val = 𝟙 c := Subsingleton.elim _ _
  have values : a = b := by simpa only [arrow, D.map_id_apply] using f.property
  subst b
  rfl

private theorem elements_endomorphism {D : World ⥤ Type} {x : D.Elements} (f : x ⟶ x) :
    f = 𝟙 x := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)

def identityTail : NegativeTail Tail := NegativeTail.constant ((Functor.const World).obj Bool)

open scoped Classical in
noncomputable def strictTail : NegativeTail Tail where
  restriction := {
    app x := ↾fun δ => if x.2.lower = x.2.upper then δ else false
    naturality x y f := by
      have same := elements_eq f
      subst y
      rw [elements_endomorphism f]
      simp }
  identity _ _ _ := by simp
  composition c p δ := by
    classical
    change (if p.first = p.middle then
      (if p.middle = p.last then δ else false) else false) =
      (if p.first = p.last then δ else false)
    by_cases first : p.first = p.middle
    · simp only [first, if_true]
    · have different : p.first ≠ p.last := by
        intro same
        exact first (p.firstIncluded.antisymm (same ▸ p.lastIncluded))
      simp only [first, different, if_false]

abbrev Base : World ⥤ Type := (Functor.const World).obj PUnit
abbrev Booleans : Base.Elements ⥤ Type := (Functor.const Base.Elements).obj Bool

def basePoint (c : World) : Base.Elements := ⟨c, PUnit.unit⟩

noncomputable def result : Algebra (totalFunctor Tail).Elements :=
  constantMotive Tail (monad.free.obj Booleans)

noncomputable def positive (N : NegativeTail Tail) : PositiveFamily N result :=
  PositiveFamily.constant N (monad.free.obj Booleans)

def body : Body result where
  app x := ↾fun _ => Behavior.pure x.2.2
  naturality x y f := by
    have same := elements_eq f
    subst y
    rw [elements_endomorphism f]
    rfl

private theorem eqToHom_heq {D : Type} [Category.{0} D] {X Y : D ⥤ Type}
    (same : X = Y) (x : D) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

theorem chosen (N : NegativeTail Tail) (x : (totalFunctor Tail).Elements)
    (a : (MembershipTransport.generators Tail).obj x) :
    (chosenMap (positive N) body).app x a = Behavior.pure (B := Booleans)
      (c := ⟨x.1, PUnit.unit⟩)
      (N.restriction.app ⟨x.1, ⟨Behavior.pure a.val, x.2.1,
        singleton_included x.2.1 a.val a.property⟩⟩ x.2.2) := by
  let w : (witnesses Tail).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let y := (CategoryOfElements.map (bodyIndex Tail N)).obj w
  let v := body.app y PUnit.unit
  have moved := eqToHom_heq
    (congrArg (fun k => reindex k result.A) (bodyIndex_lift Tail N)) w v
  have index := congrArg (fun k => (k.app x.1 w.2).2) (bodyIndex_lift Tail N)
  exact eq_of_heq (moved.trans (heq_of_eq (congrArg
    (fun δ : Bool => Behavior.pure (B := Booleans) (c := ⟨x.1, PUnit.unit⟩) δ) index)))

open scoped Classical in
theorem extension_current (N : NegativeTail Tail) (x : (totalFunctor Tail).Elements) :
    ((extend (positive N) body).app x PUnit.unit).app
      (𝟙 (basePoint x.1)) =
      (x.2.1.app (𝟙 x.1)).attach.image (fun a =>
        N.restriction.app ⟨x.1, ⟨Behavior.pure a.val, x.2.1,
          singleton_included x.2.1 a.val a.property⟩⟩ x.2.2) := by
  classical
  change ((((classify (evidence (positive N) body)).app x PUnit.unit).extendContext
    (baseProjection Tail)).app (𝟙 (basePoint x.1))).biUnion
      (fun R => R.app (𝟙 (basePoint x.1))) = _
  erw [Behavior.extendContext_current, evidence_future, Finset.image_biUnion]
  simp only [chosen]
  apply Finset.ext
  intro v
  constructor
  · intro member
    obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp member
    exact (Finset.mem_image (β := Bool)).mpr ⟨a, ha, (Finset.mem_singleton.mp hv).symm⟩
  · intro member
    obtain ⟨a, ha, same⟩ := (Finset.mem_image (β := Bool)).mp member
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_singleton.mpr same.symm⟩

noncomputable def full (c : World) : Behavior Values c :=
  FreeTransport.generated ({false, true} : Finset Bool)

theorem full_current (c : World) : (full c).app (𝟙 c) = ({false, true} : Finset Bool) :=
  FreeTransport.generated_current _

theorem singleton_ne_full (c : World) (a : Bool) :
    Behavior.pure (B := Values) (c := c) a ≠ full c := by
  intro same
  have current := congrArg (fun R => R.app (𝟙 c)) same
  rw [full_current] at current
  change ({a} : Finset Bool) = {false, true} at current
  cases a with
  | false => exact (by decide : ({false} : Finset Bool) ≠ {false, true}) current
  | true => exact (by decide : ({true} : Finset Bool) ≠ {false, true}) current

theorem identity_extension (c : World) :
    ((extend (positive identityTail) body).app ⟨c, ⟨full c, true⟩⟩ PUnit.unit).app
      (𝟙 (basePoint c)) = {true} := by
  rw [extension_current]
  change ((full c).app (𝟙 c)).attach.image (fun _ => true) = {true}
  rw [full_current]
  exact (show ({false, true} : Finset Bool).attach.image (fun _ => true) = {true} by decide)

theorem strict_extension (c : World) :
    ((extend (positive strictTail) body).app ⟨c, ⟨full c, true⟩⟩ PUnit.unit).app
      (𝟙 (basePoint c)) = {false} := by
  classical
  rw [extension_current]
  change ((full c).app (𝟙 c)).attach.image
    (fun a => if Behavior.pure a.val = full c then true else false) = {false}
  simp only [singleton_ne_full, if_false]
  rw [full_current]
  exact (show ({false, true} : Finset Bool).attach.image (fun _ => false) = {false} by decide)

theorem extensions_differ : extend (positive identityTail) body ≠ extend (positive strictTail) body := by
  intro same
  let c : World := ⟨PUnit.unit⟩
  have current := congrArg (fun t : Section result.A =>
    (t.app ⟨c, ⟨full c, true⟩⟩ PUnit.unit).app (𝟙 (basePoint c))) same
  rw [identity_extension, strict_extension] at current
  exact (by decide : ({true} : Finset Bool) ≠ {false}) current

theorem transport_data_can_change_extension :
    ∃ (negative₁ negative₂ : NegativeTail Tail)
      (result : Algebra (totalFunctor Tail).Elements)
      (positive₁ : PositiveFamily negative₁ result)
      (positive₂ : PositiveFamily negative₂ result)
      (body : Body result), extend positive₁ body ≠ extend positive₂ body :=
  ⟨identityTail, strictTail, result, positive identityTail, positive strictTail, body,
    extensions_differ⟩

def collapse : Values ⟶ FutureEvidence.diagram Values where
  app _ := ↾fun _ => Behavior.pure false
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Behavior.ext
    intro d f
    rfl

noncomputable def pulledTail : NegativeTail Tail :=
  KleisliRefinement.negativeTail collapse strictTail

theorem collapse_singleton (c : World) (a : Bool) :
    (Safety.kleisli collapse).app c (Behavior.pure a) = Behavior.pure (B := Values) false :=
  congrArg (fun k => k.app c a) (KleisliRefinement.unit_kleisli collapse)

theorem collapse_full (c : World) :
    (Safety.kleisli collapse).app c (full c) = Behavior.pure (B := Values) false := by
  classical
  apply Behavior.ext
  intro d f
  rw [Safety.kleisli_component]
  have component : (full c).app f = ({false, true} : Finset Bool) := by
    apply Finset.ext
    intro b
    constructor
    · intro member
      obtain ⟨a, ha, same⟩ := Finset.mem_image.mp member
      exact same ▸ ha
    · intro member
      exact Finset.mem_image.mpr ⟨b, member, rfl⟩
  rw [component]
  apply Finset.ext
  intro b
  constructor
  · intro member
    obtain ⟨a, _, hb⟩ := Finset.mem_biUnion.mp member
    exact hb
  · intro member
    exact Finset.mem_biUnion.mpr ⟨false, Finset.mem_insert_self (α := Bool) _ _, member⟩

theorem pulled_restriction (c : World) (a : Bool)
    (included : (Behavior.pure (B := Values) (c := c) a).Included (full c)) (δ : Bool) :
    pulledTail.restriction.app ⟨c, ⟨Behavior.pure a, full c, included⟩⟩ δ = δ := by
  classical
  change (if (Safety.kleisli collapse).app c (Behavior.pure a) =
    (Safety.kleisli collapse).app c (full c) then δ else false) = δ
  rw [collapse_singleton, collapse_full, if_pos rfl]

theorem pulled_extension (c : World) :
    ((extend (positive pulledTail) body).app ⟨c, ⟨full c, true⟩⟩ PUnit.unit).app
      (𝟙 (basePoint c)) = {true} := by
  rw [extension_current]
  simp only [pulled_restriction]
  rw [full_current]
  exact (show ({false, true} : Finset Bool).attach.image (fun _ => true) = {true} by decide)

theorem final_extension (c : World) :
    ((extend (positive strictTail) body).app
      ⟨c, ⟨(Safety.kleisli collapse).app c (full c), true⟩⟩ PUnit.unit).app
        (𝟙 (basePoint c)) = {true} := by
  rw [collapse_full]
  exact congrArg (fun t : Body result =>
    (t.app ⟨c, ⟨false, true⟩⟩ PUnit.unit).app (𝟙 (basePoint c)))
      (unit_law (positive strictTail) body)

theorem regenerating_changes_extension :
    extend (positive pulledTail) body ≠ extend (positive strictTail) body := by
  intro same
  let c : World := ⟨PUnit.unit⟩
  have current := congrArg (fun t : Section result.A =>
    (t.app ⟨c, ⟨full c, true⟩⟩ PUnit.unit).app (𝟙 (basePoint c))) same
  rw [pulled_extension, strict_extension] at current
  exact (by decide : ({true} : Finset Bool) ≠ {false}) current

end MinervaOrder.FutureEvidence.TransportChoice

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.identityTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.identityTail

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.strictTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.strictTail

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.basePoint

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.result

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.positive

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.body

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.chosen

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.extension_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.extension_current

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.full

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.full_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.full_current

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.singleton_ne_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.singleton_ne_full

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.identity_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.identity_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.strict_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.strict_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.extensions_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.extensions_differ

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.transport_data_can_change_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.transport_data_can_change_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.collapse

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.pulledTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.pulledTail

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.collapse_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.collapse_singleton

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.collapse_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.collapse_full

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.pulled_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.pulled_restriction

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.pulled_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.pulled_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.final_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.final_extension

/-- info: 'MinervaOrder.FutureEvidence.TransportChoice.regenerating_changes_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.TransportChoice.regenerating_changes_extension

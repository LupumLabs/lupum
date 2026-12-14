import Minerva.Affect.Geometry.Gluing

/-! The ordinary closed value carrier cannot lift its prescribed unit to a full map. -/

namespace Minerva.Affect.Geometry

open CategoryTheory MinervaOrder.FutureEvidence AlgebraOrder

universe u
variable {C : Type u} [Category.{u} C]

theorem cut_eq_bottom_of_open_subsingleton (T : Tope C) (X : Algebra C)
    (single : ∀ c, T.holds c → Subsingleton (X.A.obj c)) {c : C} (x : X.A.obj c) :
    cut X (T.cosieve c) x = Algebra.bottom X c := by
  apply Le.antisymm _ (bottom_le X _)
  apply (Cut.le_iff X _ _ _).mpr
  intro d f inside
  rw [(single d inside).elim (X.A.map f x) (X.A.map f (Algebra.bottom X c))]
  exact Le.refl X _

/-- A full map into an open-singleton algebra must collapse every nonzero cut. -/
theorem not_injective_of_nonzero_cut (T : Tope C) {X Y : Algebra C} (h : X ⟶ Y)
    (single : ∀ c, T.holds c → Subsingleton (Y.A.obj c)) {c : C} (x : X.A.obj c)
    (nonzero : cut X (T.cosieve c) x ≠ Algebra.bottom X c) :
    ¬ Function.Injective (h.f.app c) := by
  intro injective
  apply nonzero
  apply injective
  rw [Cut.hom, cut_eq_bottom_of_open_subsingleton T Y single, Algebra.hom_bottom]

namespace ClosedUnit

abbrev Values : Bool ⥤ Type := (Functor.const Bool).obj PUnit

noncomputable def source : Algebra Bool := monad.free.obj Values

def future : Tope Bool where
  holds c := c = true
  up := by
    intro c d f h
    subst c
    have below := leOfHom f
    cases d
    · exact False.elim ((by decide : ¬ true ≤ false) below)
    · rfl

noncomputable def now : Behavior Values false := Behavior.pure PUnit.unit
noncomputable def later : Behavior Values false := now.mask (future.cosieve false)

/-- The ordinary closed modality keeps the closed world and collapses the open one. -/
def closed : Bool ⥤ Type where
  obj c := match c with
    | false => Behavior Values false
    | true => PUnit
  map := by
    intro c d f
    cases c <;> cases d
    · exact 𝟙 _
    · exact ↾fun _ => PUnit.unit
    · exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
    · exact 𝟙 _
  map_id c := by cases c <;> rfl
  map_comp := by
    intro c d e f g
    cases c <;> cases d <;> cases e
    all_goals try rfl
    all_goals have impossible : ¬ true ≤ false := by decide
    all_goals first
      | exact False.elim (impossible (leOfHom f))
      | exact False.elim (impossible (leOfHom g))

def unit : source.A ⟶ closed where
  app c := match c with
    | false => 𝟙 _
    | true => ↾fun _ => PUnit.unit
  naturality := by
    intro c d f
    cases c <;> cases d
    · have hf : f = 𝟙 false := Subsingleton.elim _ _
      subst f
      simp [closed]
    · rfl
    · exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
    · rfl

theorem cut_now : cut source (future.cosieve false) now = later := Cut.free _ _ _

theorem later_ne_empty : later ≠ Behavior.empty := by
  intro same
  have member : PUnit.unit ∈ later.app (homOfLE (show false ≤ true by decide)) := by
    exact (Behavior.mem_mask now _ _ (PUnit.unit : Values.obj true)).mpr
      ⟨rfl, (Behavior.pure_app_mem _ _ _).mpr rfl⟩
  rw [same] at member
  exact Finset.notMem_empty _ member

theorem later_ne_now : later ≠ now := by
  intro same
  have member : PUnit.unit ∈ later.app (𝟙 false) := by
    rw [same, now, Behavior.pure_current]
    exact Finset.mem_singleton_self _
  exact Bool.false_ne_true ((Behavior.mem_mask _ _ _ _).mp member).1

theorem now_ne_empty : now ≠ Behavior.empty := by
  intro same
  have member : PUnit.unit ∈ now.app (𝟙 false) := by
    rw [now, Behavior.pure_current]
    exact Finset.mem_singleton_self _
  rw [same] at member
  exact Finset.notMem_empty _ member

theorem later_fixed : cut source (future.cosieve false) later = later := by
  rw [← cut_now]
  exact Cut.idem source _ _

theorem now_not_fixed : cut source (future.cosieve false) now ≠ now := by
  rw [cut_now]
  exact later_ne_now

theorem same_open_restriction :
    source.A.map (homOfLE (show false ≤ true by decide)) later =
      source.A.map (homOfLE (show false ≤ true by decide)) now := by
  apply Behavior.ext_mem
  intro d f x
  change x ∈ later.app _ ↔ x ∈ now.app _
  rw [later, Behavior.mem_mask]
  have hd : d = true := by
    cases d
    · exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
    · rfl
  subst d
  exact and_iff_right rfl

/-- Quantification over the carrier isomorphism includes every action on the prescribed diagram. -/
theorem no_closed_unit (Q : Algebra Bool) (carrier : Q.A ≅ closed) (h : source ⟶ Q)
    (prescribed : h.f ≫ carrier.hom = unit) : False := by
  have single : ∀ c, future.holds c → Subsingleton (Q.A.obj c) := by
    intro c hc
    change c = true at hc
    subst c
    refine ⟨fun x y => ?_⟩
    have same : carrier.hom.app true x = carrier.hom.app true y := by
      change (_ : PUnit) = _
      exact Subsingleton.elim _ _
    have back := congrArg (fun z => carrier.inv.app true z) same
    simpa using back
  apply not_injective_of_nonzero_cut future h single now
    (by rw [cut_now]; exact later_ne_empty)
  intro x y same
  have point := congrArg (fun k : source.A ⟶ closed => k.app false) prescribed
  have same' := congrArg (fun z => carrier.hom.app false z) same
  change (h.f ≫ carrier.hom).app false x = (h.f ≫ carrier.hom).app false y at same'
  rw [point] at same'
  exact same'

end ClosedUnit
end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.cut_eq_bottom_of_open_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.cut_eq_bottom_of_open_subsingleton

/-- info: 'Minerva.Affect.Geometry.not_injective_of_nonzero_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.not_injective_of_nonzero_cut

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.Values

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.source

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.future' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.future

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.now

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.later

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.closed

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.unit

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.cut_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.cut_now

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.later_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.later_ne_empty

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.later_ne_now' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.later_ne_now

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.now_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.now_ne_empty

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.later_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.later_fixed

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.now_not_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.now_not_fixed

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.same_open_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.same_open_restriction

/-- info: 'Minerva.Affect.Geometry.ClosedUnit.no_closed_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.ClosedUnit.no_closed_unit

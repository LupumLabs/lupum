import Minerva.Affect.ScheduleBank.Host
import MinervaOrder.FutureEvidenceReturnKernel

/-! Ordered finite rows realize the existing displayed-return family on the
unbounded Nat clock. The semantic section is constructed from complete-profile
singleton evidence, independently of dependent extension. Rows remain supplied
data; their support does not recover source positions or formation records. -/

namespace Minerva.Integration.OrderedReturnKernel

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {A Y : Type} {ρ : Y → A}

/-- Every supplied row is finite and timed. Its entire output value projects
to the input; no global enumeration of output values is required. -/
structure OrderedRows (ρ : Y → A) where
  rows : A → Bank Y
  over : ∀ a event, event ∈ rows a → ρ event.value = a

namespace OrderedRows

/-- The actual kernel uses every future row of the retained finite bank. -/
noncomputable def kernel (χ : OrderedRows ρ) :
    ReturnDisplay.Kernel (𝟙 (values A)) (Bank.valueMap ρ) where
  map :=
    { app := fun c => ↾fun a => (χ.rows a).behavior c
      naturality _ _ _ := rfl }
  support a f y member := by
    obtain ⟨event, retained, _, same⟩ := Bank.mem_query.mp (List.mem_toFinset.mp member)
    exact same ▸ χ.over a event retained

theorem kernel_future (χ : OrderedRows ρ) {c n : Nat} (a : A) (future : c ⟶ n) :
    (χ.kernel.map.app c a).app future = ((χ.rows a).query n).toFinset := rfl

theorem kernel_mem (χ : OrderedRows ρ) {c n : Nat} (a : A) (future : c ⟶ n) (y : Y) :
    y ∈ (χ.kernel.map.app c a).app future ↔ y ∈ (χ.rows a).query n :=
  List.mem_toFinset

private abbrev Point (A : Type) :=
  (totalFunctor (ReturnDisplay.tail (values A))).Elements

private noncomputable def endpoints (χ : OrderedRows ρ) (x : Point A) :
    Finset ((ReturnDisplay.totalFamily (Bank.valueMap ρ)).obj x) :=
  ((x.2.1.app (𝟙 x.1)).biUnion (fun a => ((χ.rows a).query x.1).toFinset)).subtype
    (fun y => x.2.1 = Behavior.pure (ρ y))

private theorem mem_endpoints (χ : OrderedRows ρ) (x : Point A)
    (w : (ReturnDisplay.totalFamily (Bank.valueMap ρ)).obj x) :
    w ∈ χ.endpoints x ↔ w.val ∈ (χ.rows (ρ w.val)).query x.1 := by
  change w ∈ Finset.subtype (fun y => x.2.1 = Behavior.pure (ρ y))
    ((x.2.1.app (𝟙 x.1)).biUnion (fun a => ((χ.rows a).query x.1).toFinset)) ↔ _
  rw [Finset.mem_subtype]
  change w.val ∈ (x.2.1.app (𝟙 x.1)).biUnion
    (fun a => ((χ.rows a).query x.1).toFinset) ↔ _
  have current : x.2.1.app (𝟙 x.1) = {ρ w.val} :=
    congrArg (fun R : Behavior (values A) x.1 => R.app (𝟙 x.1)) w.property
  rw [current]
  constructor
  · intro member
    obtain ⟨a, retained, inside⟩ := Finset.mem_biUnion.mp member
    have same : a = ρ w.val := Finset.mem_singleton.mp retained
    exact List.mem_toFinset.mp (same ▸ inside)
  · intro member
    exact Finset.mem_biUnion.mpr
      ⟨ρ w.val, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩

private noncomputable def endpointEvidence (χ : OrderedRows ρ) :
    Computation (ReturnDisplay.totalFamily (Bank.valueMap ρ)) where
  app := χ.endpoints
  transport f w member := by
    apply (mem_endpoints χ _ _).mpr
    exact Bank.query_mono (χ.rows (ρ w.val)) (leOfHom f.val)
      ((mem_endpoints χ _ w).mp member)

/-- This complete-profile section is defined directly by retained row outputs
whose displayed singleton equation holds at each actual future point. -/
noncomputable def profileSection (χ : OrderedRows ρ) :
    Section (ReturnDisplay.positiveMotive (Bank.valueMap ρ)).A :=
  classify χ.endpointEvidence

/-- The output is the complete value, including any dependent packet fields.
The displayed argument itself retains equality of the entire future profile. -/
theorem profileSection_mem (χ : OrderedRows ρ) {x y : Point A} (future : x ⟶ y)
    (w : (ReturnDisplay.totalFamily (Bank.valueMap ρ)).obj y) :
    w ∈ (χ.profileSection.app x PUnit.unit).app future ↔
      w.val ∈ (χ.rows (ρ w.val)).query y.1 :=
  mem_endpoints χ y w

/-- Erasing the displayed proof still requires its complete singleton equation;
it is never inferred from the current row alone. -/
theorem profileSection_values (χ : OrderedRows ρ) {x y : Point A} (future : x ⟶ y)
    (value : Y) :
    value ∈ ((χ.profileSection.app x PUnit.unit).app future).image Subtype.val ↔
      value ∈ (χ.rows (ρ value)).query y.1 ∧ y.2.1 = Behavior.pure (ρ value) := by
  constructor
  · intro member
    obtain ⟨w, inside, same⟩ := Finset.mem_image.mp member
    subst value
    exact ⟨(χ.profileSection_mem future w).mp inside, w.property⟩
  · rintro ⟨member, singleton⟩
    exact Finset.mem_image.mpr
      ⟨⟨value, singleton⟩, (χ.profileSection_mem future _).mpr member, rfl⟩

/-- Algebraicity concerns every joined second-order complete behavior, including
ones not presented by a finite schedule. -/
theorem profileSection_algebraic (χ : OrderedRows ρ) :
    AlgebraicSection.Algebraic (ReturnDisplay.positiveFamily (Bank.valueMap ρ)) χ.profileSection := by
  intro x Z joined
  apply Behavior.ext
  intro y future
  apply Finset.ext
  intro w
  change w ∈ (χ.profileSection.app x PUnit.unit).app future ↔
    w ∈ (((AlgebraicSection.pairs x Z).map
      (AlgebraicSection.along (ReturnDisplay.positiveTransport (Bank.valueMap ρ)).f
        χ.profileSection)).join).app future
  rw [χ.profileSection_mem future w, Behavior.mem_join]
  constructor
  · intro member
    have current : ρ w.val ∈ y.2.1.app (𝟙 y.1) := by
      have same : y.2.1.app (𝟙 y.1) = {ρ w.val} :=
        congrArg (fun R : Behavior (values A) y.1 => R.app (𝟙 y.1)) w.property
      exact same.symm ▸ Finset.mem_singleton_self _
    have same : y.2.1 = Z.join.restrict future.val := by
      rw [joined]
      exact (congrArg Sigma.fst future.property).symm
    rw [same] at current
    change ρ w.val ∈ (Z.app (future.val ≫ 𝟙 y.1)).biUnion
      (fun Q => Q.app (𝟙 y.1)) at current
    rw [Category.comp_id] at current
    obtain ⟨Q, retained, inside⟩ := Finset.mem_biUnion.mp current
    let below : (AlgebraicSection.members (ReturnDisplay.tail (values A))).obj y :=
      ⟨Q, AlgebraicSection.member_included future joined retained⟩
    have singleton : Q = Behavior.pure (ρ w.val) :=
      Behavior.Included.antisymm (w.property ▸ below.property)
        (singleton_included Q (ρ w.val) inside)
    let lower : (ReturnDisplay.lowerFamily (Bank.valueMap ρ)).obj
        (AlgebraicSection.pair y below) := ⟨w.val, singleton⟩
    refine ⟨(AlgebraicSection.along (ReturnDisplay.positiveTransport (Bank.valueMap ρ)).f
      χ.profileSection).app y below,
      (Behavior.mem_map _ _ future _).mpr
        ⟨below, (AlgebraicSection.mem_pairs Z future below).mpr retained, rfl⟩, ?_⟩
    change w ∈ ((ReturnDisplay.positiveTransport (Bank.valueMap ρ)).f.app
      (AlgebraicSection.pair y below) _).app (𝟙 y)
    apply (ReturnDisplay.positiveTransport_mem (Bank.valueMap ρ)
      (AlgebraicSection.pair y below) _ w).mpr
    exact ⟨lower, (χ.profileSection_mem (𝟙 _) lower).mpr member, rfl⟩
  · rintro ⟨R, retained, inside⟩
    obtain ⟨below, _, rfl⟩ := (Behavior.mem_map _ _ future R).mp retained
    change w ∈ ((ReturnDisplay.positiveTransport (Bank.valueMap ρ)).f.app
      (AlgebraicSection.pair y below) _).app (𝟙 y) at inside
    obtain ⟨lower, member, same⟩ := (ReturnDisplay.positiveTransport_mem (Bank.valueMap ρ)
      (AlgebraicSection.pair y below) _ w).mp inside
    have row := (χ.profileSection_mem (𝟙 _) lower).mp member
    change lower.val ∈ (χ.rows (ρ lower.val)).query y.1 at row
    simpa only [same] using row

/-- The boundary uses the actual kernel algebra map on the constructed exact
return body. Neither this definition nor profileSection calls dependent extension. -/
noncomputable def body (χ : OrderedRows ρ) :
    Body (ReturnDisplay.positiveMotive (Bank.valueMap ρ)) :=
  mapBody χ.kernel.algebraMap (ReturnAdmission.body (values A))

theorem body_apply (χ : OrderedRows ρ) (n : Nat) (a : A) :
    χ.body.app ⟨n, ⟨a, PUnit.unit⟩⟩ PUnit.unit =
      χ.kernel.liftProfile ⟨n, ⟨Behavior.pure a, PUnit.unit⟩⟩ ⟨a, rfl⟩ := by
  change χ.kernel.algebraMap.f.app _ (Behavior.pure ⟨a, rfl⟩) = _
  exact χ.kernel.algebraMap_pure _ _

theorem restrict_profileSection (χ : OrderedRows ρ) :
    AlgebraicSection.restrict χ.profileSection = χ.body := by
  apply NatTrans.ext
  funext x
  rcases x with ⟨n, a, ⟨⟩⟩
  apply ConcreteCategory.hom_ext
  intro terminal
  cases terminal
  rw [body_apply]
  apply Behavior.ext
  intro y future
  apply Finset.ext
  intro w
  rw [ReturnDisplay.Kernel.mem_liftProfile, χ.kernel_mem]
  change w ∈ (χ.profileSection.app _ PUnit.unit).app _ ↔ _
  rw [χ.profileSection_mem]
  have same : ρ w.val = a := by
    have point := congrArg Sigma.fst future.property
    have pure := point.trans w.property
    have current := congrArg (fun R : Behavior (values A) y.1 => R.app (𝟙 y.1)) pure
    exact (Finset.singleton_inj.mp current).symm
  rw [same]

theorem profileSection_eq_extend (χ : OrderedRows ρ) :
    χ.profileSection = DependentExtension.extend
      (ReturnDisplay.positiveFamily (Bank.valueMap ρ)) χ.body := by
  have recovered := AlgebraicSection.algebraic_extend_restrict
    (ReturnDisplay.positiveFamily (Bank.valueMap ρ)) χ.profileSection_algebraic
  rw [χ.restrict_profileSection] at recovered
  exact recovered.symm

end OrderedRows

/-- All retained releases are reachable on Nat. Both current membership and
eventual singleton support are necessary for equality of complete profiles. -/
theorem behavior_eq_pure_iff (bank : Bank A) (n : Nat) (a : A) :
    bank.behavior n = Behavior.pure a ↔
      a ∈ bank.query n ∧ ∀ event ∈ bank, event.value = a := by
  constructor
  · intro same
    constructor
    · have current : (bank.query n).toFinset = {a} :=
        congrArg (fun R : Behavior (values A) n => R.app (𝟙 n)) same
      exact List.mem_toFinset.mp (current.symm ▸ Finset.mem_singleton_self a)
    · intro event retained
      have member : event.value ∈ (bank.behavior n).app (homOfLE (Nat.le_max_left n event.release)) :=
        List.mem_toFinset.mpr (Bank.mem_query.mpr
          ⟨event, retained, Nat.le_max_right n event.release, rfl⟩)
      rw [same] at member
      exact Finset.mem_singleton.mp member
  · rintro ⟨current, all⟩
    apply Behavior.ext
    intro endpoint future
    apply Finset.ext
    intro value
    change value ∈ (bank.query endpoint).toFinset ↔ value ∈ ({a} : Finset A)
    constructor
    · intro member
      obtain ⟨event, retained, _, same⟩ := Bank.mem_query.mp (List.mem_toFinset.mp member)
      exact Finset.mem_singleton.mpr (same ▸ all event retained)
    · intro member
      rw [Finset.mem_singleton] at member
      subst value
      exact List.mem_toFinset.mpr (Bank.query_mono bank (leOfHom future) current)

/-- The actual signed point of a retained finite source bank. -/
noncomputable def bankPoint (bank : Bank A) (n : Nat) :
    (totalFunctor (ReturnDisplay.tail (values A))).Elements :=
  ⟨n, ⟨bank.behavior n, PUnit.unit⟩⟩

/-- Source-bank restriction is the existing complete-profile restriction. -/
noncomputable def bankArrow (bank : Bank A) {c n : Nat} (future : c ⟶ n) :
    bankPoint bank c ⟶ bankPoint bank n :=
  CategoryOfElements.homMk _ _ future rfl

namespace SourceView

variable {W V Z : Type}

/-- Survival compares every retained parent, including unreleased events. -/
def Survives (parents : Bank A) (observe : W → Y) (ρ : Y → A) (witness : W) : Prop :=
  ∀ event ∈ parents, event.value = ρ (observe witness)

/-- Selection retains the original witnesses, event order and releases. -/
@[reducible]
noncomputable def selected (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A) :
    Bank W := raw.filter (fun event => decide (Survives parents observe ρ event.value))

private theorem query_filter {α : Type} (bank : Bank α) (predicate : α → Prop) (endpoint : Nat) :
    Bank.query (bank.filter (fun event => decide (predicate event.value))) endpoint =
      (bank.query endpoint).filter (fun value => decide (predicate value)) := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
      by_cases accepted : predicate event.value <;> by_cases released : event.release ≤ endpoint <;>
        simp [accepted, released, Bank.query_cons, ih]

theorem selected_query (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (endpoint : Nat) :
    (selected parents raw observe ρ).query endpoint =
      (raw.query endpoint).filter (fun witness => decide (Survives parents observe ρ witness)) :=
  query_filter raw (Survives parents observe ρ) endpoint

theorem mem_selected_query (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (witness : W) (endpoint : Nat) :
    witness ∈ (selected parents raw observe ρ).query endpoint ↔
      witness ∈ raw.query endpoint ∧ Survives parents observe ρ witness := by
  rw [selected_query]
  simp only [List.mem_filter, decide_eq_true_eq]

theorem selected_sublist (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A) :
    (selected parents raw observe ρ).Sublist raw := List.filter_sublist

theorem selected_query_sublist (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (endpoint : Nat) : ((selected parents raw observe ρ).query endpoint).Sublist (raw.query endpoint) := by
  rw [selected_query]
  exact List.filter_sublist

/-- Released witnesses supply their own current parent; survival supplies all futures. -/
theorem selected_singleton (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (available : ∀ endpoint witness, witness ∈ raw.query endpoint →
      ρ (observe witness) ∈ parents.query endpoint)
    (witness : W) (endpoint : Nat)
    (member : witness ∈ (selected parents raw observe ρ).query endpoint) :
    parents.behavior endpoint = Behavior.pure (ρ (observe witness)) := by
  obtain ⟨retained, survives⟩ := (mem_selected_query parents raw observe ρ witness endpoint).mp member
  exact (behavior_eq_pure_iff parents endpoint (ρ (observe witness))).mpr
    ⟨available endpoint witness retained, survives⟩

/-- The observation may retain the entire witness by choosing identity. -/
@[reducible]
noncomputable def display (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (available : ∀ endpoint witness, witness ∈ raw.query endpoint →
      ρ (observe witness) ∈ parents.query endpoint)
    (endpoint : Nat)
    (witness : { witness : W // witness ∈ (selected parents raw observe ρ).query endpoint }) :
    (ReturnDisplay.totalFamily (Bank.valueMap ρ)).obj (bankPoint parents endpoint) :=
  ⟨observe witness.val, selected_singleton parents raw observe ρ available witness.val endpoint witness.property⟩

@[reducible]
noncomputable def displayedQuery (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (available : ∀ endpoint witness, witness ∈ raw.query endpoint →
      ρ (observe witness) ∈ parents.query endpoint)
    (endpoint : Nat) :=
  ((selected parents raw observe ρ).query endpoint).attach.map
    (display parents raw observe ρ available endpoint)

/-- Erasing only singleton proofs preserves the chosen observations in source order. -/
theorem displayedQuery_values (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (available : ∀ endpoint witness, witness ∈ raw.query endpoint →
      ρ (observe witness) ∈ parents.query endpoint)
    (endpoint : Nat) :
    (displayedQuery parents raw observe ρ available endpoint).map Subtype.val =
      ((selected parents raw observe ρ).query endpoint).map observe := by
  simp only [displayedQuery, List.map_map, Function.comp_def, List.attach_map_val]

theorem displayedQuery_mem (parents : Bank A) (raw : Bank W) (observe : W → Y) (ρ : Y → A)
    (available : ∀ endpoint witness, witness ∈ raw.query endpoint →
      ρ (observe witness) ∈ parents.query endpoint)
    (endpoint : Nat)
    (answer : (ReturnDisplay.totalFamily (Bank.valueMap ρ)).obj (bankPoint parents endpoint)) :
    answer ∈ displayedQuery parents raw observe ρ available endpoint ↔
      answer.val ∈ ((selected parents raw observe ρ).query endpoint).map observe := by
  constructor
  · intro member
    obtain ⟨witness, _, same⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨witness.val, witness.property, congrArg Subtype.val same⟩
  · intro member
    obtain ⟨witness, retained, same⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨⟨witness, retained⟩, List.mem_attach _ _, Subtype.ext same⟩

/-- Witness maps may change display types while preserving the same parent projection. -/
theorem selected_map (parents : Bank A) (raw : Bank W) (observe : W → Y) (otherObserve : V → Z)
    (ρ : Y → A) (otherρ : Z → A) (mapWitness : W → V)
    (parent : ∀ witness, otherρ (otherObserve (mapWitness witness)) = ρ (observe witness)) :
    Bank.map mapWitness (selected parents raw observe ρ) =
      selected parents (Bank.map mapWitness raw) otherObserve otherρ := by
  induction raw with
  | nil => rfl
  | cons event raw ih =>
      have same : Survives parents otherObserve otherρ (mapWitness event.value) ↔
          Survives parents observe ρ event.value := by
        simp only [Survives, parent]
      simp only [selected, Bank.map] at ih ⊢
      by_cases survives : Survives parents observe ρ event.value <;>
        simp [same, survives, ih]

/-- Endpoint certificates suffice when only the ordered query map is supplied. -/
theorem selected_query_map (parents : Bank A) (raw : Bank W) (otherRaw : Bank V)
    (observe : W → Y) (otherObserve : V → Z) (ρ : Y → A) (otherρ : Z → A)
    (mapWitness : W → V)
    (parent : ∀ witness, otherρ (otherObserve (mapWitness witness)) = ρ (observe witness))
    (endpoint : Nat) (query : (raw.query endpoint).map mapWitness = otherRaw.query endpoint) :
    ((selected parents raw observe ρ).query endpoint).map mapWitness =
      (selected parents otherRaw otherObserve otherρ).query endpoint := by
  rw [selected_query, selected_query, ← query, List.filter_map]
  apply congrArg (List.map mapWitness)
  apply congrArg (fun predicate : W → Bool => (raw.query endpoint).filter predicate)
  funext witness
  have same : Survives parents otherObserve otherρ (mapWitness witness) ↔
      Survives parents observe ρ witness := by
    simp only [Survives, parent]
  by_cases survives : Survives parents observe ρ witness <;> simp [same, survives]

end SourceView

/-- This is the all-future endpoint used by positional source adapters. The
semantic criterion retains the whole output value; positions remain in the
separately supplied source witness. -/
theorem OrderedRows.profileSection_bank_values (χ : OrderedRows ρ) (bank : Bank A)
    {c n : Nat} (future : c ⟶ n) (value : Y) :
    value ∈ ((χ.profileSection.app (bankPoint bank c) PUnit.unit).app
      (bankArrow bank future)).image Subtype.val ↔
      value ∈ (χ.rows (ρ value)).query n ∧
        ρ value ∈ bank.query n ∧ ∀ event ∈ bank, event.value = ρ value := by
  rw [χ.profileSection_values]
  exact and_congr_right fun _ => behavior_eq_pure_iff bank n (ρ value)

/-- The same endpoint is the actual selected extension, by algebraicity and
its constructed singleton boundary, rather than an assumed whole-lift law. -/
theorem OrderedRows.extend_values (χ : OrderedRows ρ)
    {x y : (totalFunctor (ReturnDisplay.tail (values A))).Elements} (future : x ⟶ y) (value : Y) :
    value ∈ (((DependentExtension.extend (ReturnDisplay.positiveFamily (Bank.valueMap ρ)) χ.body).app
      x PUnit.unit).app future).image Subtype.val ↔
      value ∈ (χ.rows (ρ value)).query y.1 ∧ y.2.1 = Behavior.pure (ρ value) := by
  rw [← χ.profileSection_eq_extend]
  exact χ.profileSection_values future value

end Minerva.Integration.OrderedReturnKernel

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel_future

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.kernel_mem

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_mem

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_values

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_algebraic

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.body

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.body_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.body_apply

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.restrict_profileSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.restrict_profileSection

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_eq_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_eq_extend

/-- info: 'Minerva.Integration.OrderedReturnKernel.behavior_eq_pure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.behavior_eq_pure_iff

/-- info: 'Minerva.Integration.OrderedReturnKernel.bankPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.bankPoint

/-- info: 'Minerva.Integration.OrderedReturnKernel.bankArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.bankArrow

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_bank_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.profileSection_bank_values

/-- info: 'Minerva.Integration.OrderedReturnKernel.OrderedRows.extend_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.OrderedRows.extend_values

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.Survives' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.Survives

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_query

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.mem_selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.mem_selected_query

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_sublist

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_query_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_query_sublist

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_singleton

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.display' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.display

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery_values

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery_mem

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_map

/-- info: 'Minerva.Integration.OrderedReturnKernel.SourceView.selected_query_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.OrderedReturnKernel.SourceView.selected_query_map

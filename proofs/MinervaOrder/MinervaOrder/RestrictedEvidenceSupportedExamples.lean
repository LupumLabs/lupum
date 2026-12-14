import MinervaOrder.RestrictedEvidenceSupportedLet
import MinervaOrder.RestrictedEvidenceFusion
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples

open CategoryTheory FunctorToTypesSlice

def inhabitedWorld : Finset Bool ⥤ Type where
  obj S := PLift S.Nonempty
  map f := ↾fun h ↦ ⟨h.down.mono (leOfHom f)⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem singleton_weakening : SingletonLifts (forget inhabitedWorld) := by
  intro a T ha d y _
  refine ⟨⟨Finset.singleton_nonempty a⟩, ?_, ?_⟩
  · cases d; rfl
  · cases y; rfl

theorem all_arrow_weakening_rejected : ¬Lifts (forget inhabitedWorld) := by
  intro h
  obtain ⟨x, _, _⟩ := h (homOfLE (Finset.empty_subset {false}))
    ⟨Finset.singleton_nonempty false⟩ PUnit.unit rfl
  exact Finset.not_nonempty_empty x.down

theorem empty_root_not_reachable :
    ¬Reachable ((Functor.const (Finset Bool)).obj Unit) := by
  intro h
  obtain ⟨a, ha, _, _⟩ := h ∅ ()
  exact Finset.notMem_empty a ha

def stage : Finset Bool ⥤ Fin 2 where
  obj S := if S.card ≤ 1 then 0 else 1
  map {S T} f := homOfLE (by
    have bound := Finset.card_le_card (leOfHom f)
    split_ifs
    · exact le_refl _
    · decide
    · omega
    · exact le_refl _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def merging : Finset Bool ⥤ Type := stage ⋙ Examples.merging

theorem merging_finite : FiniteTransport merging :=
  fun f y => Examples.merging_finite (stage.map f) y

def mergingSubstitution : SingletonSubstitution merging ((Functor.const _).obj PUnit) :=
  ⟨forget merging, fun _ _ ha d y h => Examples.merging_weakening
    (stage.map (homOfLE (Finset.singleton_subset_iff.mpr ha))) d y h⟩

theorem merging_not_cartesian : ¬Cartesian mergingSubstitution.map := by
  intro h
  have bad : false = true := h.2
    (homOfLE (show ({false} : Finset Bool) ⊆ {false, true} by simp))
    (x := false) (y := true) rfl rfl
  cases bad

abbrev neutralRoot : Finset Bool ⥤ Type := (Functor.const _).obj PUnit

abbrev witnessType : neutralRoot.Elements ⥤ Type := (Functor.const _).obj Bool

noncomputable def twoWitnesses : Generated (finite_constant PUnit) witnessType :=
  Generated.ofSeed _ (fun _ _ => ({false, true} : Finset Bool))

theorem two_witnesses_preserved (a : Bool) :
    twoWitnesses.computation.app ⟨{a}, PUnit.unit⟩ = ({false, true} : Finset Bool) :=
  aggregate_singleton (finite_constant PUnit) witnessType
    (fun _ _ => ({false, true} : Finset Bool)) a PUnit.unit

/-- Nonunique predecessor lifts remain exact through two genuinely dependent support extensions. -/
theorem merging_third_stage {F : twoWitnesses.support.Elements ⥤ Type}
    (N : Generated twoWitnesses.finite_support F)
    {G : N.support.Elements ⥤ Type} (P : Generated N.finite_support G) :
    let M' := twoWitnesses.reindex mergingSubstitution merging_finite
    let θM := twoWitnesses.supportSubstitution mergingSubstitution merging_finite
    let N' := N.reindex θM M'.finite_support
    let θN := N.supportSubstitution θM M'.finite_support
    let P' := P.reindex θN N'.finite_support
    Lifts θN.map ∧
      ((twoWitnesses.bind (N.bind P)).reindex mergingSubstitution merging_finite).computation =
        (M'.bind (N'.bind P')).computation :=
  ⟨(N.supportSubstitutionAll
    (twoWitnesses.supportSubstitution mergingSubstitution merging_finite)
    (twoWitnesses.reindex mergingSubstitution merging_finite).finite_support).lifts, rfl⟩

noncomputable def first : Generated (finite_constant Unit) FusionExample.evidence :=
  Generated.ofSeed _ FusionExample.first

noncomputable def result : first.support.Elements ⥤ Type := (Functor.const _).obj Unit

noncomputable def second : Generated first.finite_support result :=
  Generated.ofSeed _ (fun a _ => if a then {()} else ∅)

theorem supported_wrong_origin_empty (T : Finset Bool) (d : FusionExample.context.obj T) :
    (first.bind second).computation.app ⟨T, d⟩ = ∅ := by
  classical
  have emptySeed (a : Bool) (x : FusionExample.context.obj {a}) :
      (first.seed a x).attach.sigma (fun b => second.seed a ⟨x, b⟩) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨b, w⟩ member
    have hb := b.2
    have hw := (Finset.mem_sigma.mp member).2
    change b.1 ∈ (Generated.ofSeed (finite_constant Unit) FusionExample.first).seed a x at hb
    rw [Generated.seed_ofSeed] at hb
    change w ∈ (Generated.ofSeed (B := result) first.finite_support
      (fun a _ => if a then {()} else ∅)).seed a ⟨x, b⟩ at hw
    rw [Generated.seed_ofSeed] at hw
    cases a with
    | false => exact Finset.notMem_empty _ hw
    | true => exact Finset.notMem_empty _ hb
  rw [first.bind_fusion]
  exact (congrArg
    (fun seed => aggregate (finite_constant Unit)
      (sigmaDisplay first.computation.support result) seed T d)
    (funext fun a => funext fun x => emptySeed a x)).trans (aggregate_empty_seed _ _ T d)

def lateBirth : Computation FusionExample.evidence where
  app x := if ({false, true} : Finset Bool) ⊆ x.1 then {()} else ∅
  transport := by
    intro s t f b hb
    dsimp at hb ⊢
    split_ifs at hb with h
    · rw [if_pos (h.trans (leOfHom f.val))]
      exact hb
    · exact False.elim (Finset.notMem_empty _ hb)

theorem late_birth_not_generated :
    ¬∃ M : Generated (finite_constant Unit) FusionExample.evidence,
      M.computation = lateBirth := by
  classical
  rintro ⟨M, same⟩
  have singleton (a : Bool) (x : FusionExample.context.obj {a}) :
      lateBirth.app ⟨{a}, x⟩ = ∅ := by
    have missing : ¬({false, true} : Finset Bool) ⊆ {a} := by
      intro h
      have bad := Finset.mem_singleton.mp (h (show (!a) ∈ ({false, true} : Finset Bool) by
        cases a <;> decide))
      cases a <;> cases bad
    exact if_neg missing
  have generated := M.generated {false, true} ()
  rw [same] at generated
  have emptyOutput : lateBirth.app ⟨{false, true}, ()⟩ = ∅ := generated.trans
    ((congrArg (fun seed => aggregate (finite_constant Unit) FusionExample.evidence
      seed {false, true} ()) (funext fun a => funext fun x => singleton a x)).trans
      (aggregate_empty_seed _ _ _ _))
  change (if ({false, true} : Finset Bool) ⊆ {false, true} then {()} else ∅) = ∅ at emptyOutput
  rw [if_pos (Finset.Subset.refl _)] at emptyOutput
  exact Finset.singleton_ne_empty _ emptyOutput

end MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.singleton_weakening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.singleton_weakening

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.all_arrow_weakening_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.all_arrow_weakening_rejected

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.empty_root_not_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.empty_root_not_reachable

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_finite

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_not_cartesian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_not_cartesian

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.two_witnesses_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.two_witnesses_preserved

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_third_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.merging_third_stage

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.supported_wrong_origin_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.supported_wrong_origin_empty

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.late_birth_not_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SupportedExamples.late_birth_not_generated

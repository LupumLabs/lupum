import MinervaOrder.VakarPowerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union

/-! Typed finite-choice extension implies the finite-carrier contradiction.
The conversion uses classical finite enumeration only in the semantic adapter.
The extension interface itself requires decidable equality explicitly. -/

namespace MinervaOrder.VakarFinite

abbrev Family (A : Type) := Finset A → Finset Unit

abbrev Evidence {A : Type} (B : Family A) (S : Finset A) :=
  {s : Finset Unit // s ⊆ B S}

abbrev Branches {A : Type} (B : Family A) := ∀ a, Evidence B {a}

/-- Input and output evidence are confined to their actual fibres. -/
structure Extension where
  run : ∀ {A : Type} [DecidableEq A] (B : Family A), Branches B → ∀ S, Evidence B S
  singleton : ∀ {A : Type} [DecidableEq A] (B : Family A) (f : Branches B) a,
    run B f {a} = f a
  comp : ∀ {A I : Type} [DecidableEq A] [DecidableEq I]
    (B : Family A) (g : I → Finset A) (f : Branches B) (S : Finset I),
    (run B f (S.biUnion g)).val =
      (run (fun T => B (T.biUnion g))
        (fun i => ⟨(run B f (g i)).val, by
          simpa using (run B f (g i)).property⟩) S).val

noncomputable section

open scoped Classical

private def encode {A : Type} [Finite A] (S : Set A) : Finset A :=
  S.toFinite.toFinset

@[simp] private theorem coe_encode {A : Type} [Finite A] (S : Set A) :
    (encode S : Set A) = S := Set.Finite.coe_toFinset _

@[simp] private theorem encode_coe {A : Type} [Finite A] (S : Finset A) :
    encode (S : Set A) = S := by
  apply Finset.coe_injective
  simp

@[simp] private theorem encode_singleton {A : Type} [Finite A] (a : A) :
    encode ({a} : Set A) = {a} := by
  apply Finset.coe_injective
  simp

private def family {A : Type} (B : Set A → Set Unit) : Family A :=
  fun S => encode (B S)

private def branches {A : Type} (B : Set A → Set Unit) (f : A → Set Unit)
    (hf : VakarPowerset.BranchesIn B f) : Branches (family B) :=
  fun a => ⟨encode (f a), by
    rw [← Finset.coe_subset]
    simpa [family] using hf a⟩

private def evaluate (E : Extension) {A : Type} [Finite A]
    (B : Set A → Set Unit) (f : A → Set Unit)
    (hf : VakarPowerset.BranchesIn B f) (S : Set A) : Set Unit := by
  classical
  exact (↑(E.run (family B) (branches B f hf) (encode S)).val : Set Unit)

private theorem evaluate_typed (E : Extension) {A : Type} [Finite A]
    (B : Set A → Set Unit) (f : A → Set Unit)
    (hf : VakarPowerset.BranchesIn B f) (S : Set A) : evaluate E B f hf S ⊆ B S := by
  classical
  have h := (E.run (family B) (branches B f hf) (encode S)).property
  rw [← Finset.coe_subset] at h
  simpa [evaluate, family] using h

private theorem evaluate_singleton (E : Extension) {A : Type} [Finite A]
    (B : Set A → Set Unit) (f : A → Set Unit)
    (hf : VakarPowerset.BranchesIn B f) (a : A) : evaluate E B f hf {a} = f a := by
  classical
  unfold evaluate
  rw [encode_singleton, E.singleton]
  exact coe_encode (f a)

private theorem encode_bind {A I : Type} [Finite A] [Finite I] [DecidableEq A]
    (S : Set I) (g : I → Set A) :
    encode (VakarPowerset.bind S g) = (encode S).biUnion (fun i => encode (g i)) := by
  apply Finset.coe_injective
  ext a
  simp [VakarPowerset.bind]

private theorem family_pull {A I : Type} [Finite A] [DecidableEq A]
    (B : Set A → Set Unit) (g : I → Set A) :
    family (VakarPowerset.pullFamily B g) =
      fun S => family B (S.biUnion (fun i => encode (g i))) := by
  funext S
  apply congrArg encode
  apply congrArg B
  ext a
  simp [VakarPowerset.bind]

private theorem run_congr (E : Extension) {A : Type} [DecidableEq A]
    {B C : Family A} (hBC : B = C) (f : Branches B) (g : Branches C)
    (hfg : ∀ a, (f a).val = (g a).val) (S : Finset A) :
    (E.run B f S).val = (E.run C g S).val := by
  subst C
  have same : f = g := funext (fun a => Subtype.ext (hfg a))
  rw [same]

private theorem evaluate_comp (E : Extension) {A I : Type} [Finite A] [Finite I]
    (B : Set A → Set Unit) (g : I → Set A) (f : A → Set Unit)
    (hf : VakarPowerset.BranchesIn B f) (S : Set I)
    (hs : VakarPowerset.BranchesIn (VakarPowerset.pullFamily B g)
      (fun i => evaluate E B f hf (g i))) :
    evaluate E B f hf (VakarPowerset.bind S g) =
      evaluate E (VakarPowerset.pullFamily B g) (fun i => evaluate E B f hf (g i)) hs S := by
  classical
  unfold evaluate
  rw [encode_bind, E.comp]
  apply congrArg (fun s : Finset Unit => (s : Set Unit))
  apply run_congr E (family_pull B g).symm
  intro i
  exact (encode_coe _).symm

/-- Totalization affects only invalid raw inputs, outside every required law. -/
def Extension.toFiniteExtension (E : Extension) : VakarPowerset.FiniteExtension where
  run B f S := if hf : VakarPowerset.BranchesIn B f then evaluate E B f hf S else ∅
  typed B f hf S := by
    rw [dif_pos hf]
    exact evaluate_typed E B f hf S
  singleton B f hf a := by
    rw [dif_pos hf]
    exact evaluate_singleton E B f hf a
  comp B g f hf S := by
    simp only [dif_pos hf]
    have hs : VakarPowerset.BranchesIn (VakarPowerset.pullFamily B g)
        (fun i => evaluate E B f hf (g i)) := by
      intro i
      simpa [VakarPowerset.pullFamily, VakarPowerset.bind_singleton] using
        evaluate_typed E B f hf (g i)
    rw [dif_pos hs]
    trans evaluate E (VakarPowerset.pullFamily B g) (fun i => evaluate E B f hf (g i)) hs S
    · exact evaluate_comp E B g f hf S hs
    · congr 1
      funext i
      split
      · rfl
      · contradiction

/-- Finite empty-allowed choice already excludes the unrestricted typed laws. -/
theorem no_extension : IsEmpty Extension :=
  ⟨fun E => VakarPowerset.no_finite_extension.false E.toFiniteExtension⟩

-- Typed branches cannot be reused at a different evidence family or carrier.
example (_E : Extension) (_f : Branches (fun _ : Finset Bool => {()})) : True := by
  fail_if_success
    have wrong := _E.run (fun _ : Finset Bool => ∅) _f ∅
  fail_if_success
    have wrong := _E.run (fun _ : Finset Unit => {()}) _f ∅
  trivial

end

end MinervaOrder.VakarFinite

/-- info: 'MinervaOrder.VakarFinite.no_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFinite.no_extension

/-- info: 'MinervaOrder.VakarFinite.Extension.toFiniteExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFinite.Extension.toFiniteExtension

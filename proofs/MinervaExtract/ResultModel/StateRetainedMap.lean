import ResultModel.StateRetained

/-! Dependent payload maps preserve the retained producer, both errors, and state. -/

namespace MinervaExtract.ResultModel.State.Retained

open Aeneas Aeneas.Std Result

def mapPayload {A F : Type} {B D : A → Type} (f : ∀ a, B a → D a) :
    (Σ a, core.result.Result (B a) F) → (Σ a, core.result.Result (D a) F)
  | ⟨a, .Ok b⟩ => ⟨a, .Ok (f a b)⟩
  | ⟨a, .Err error⟩ => ⟨a, .Err error⟩

theorem mapPayload_id {A F : Type} {B : A → Type}
    (p : Σ a, core.result.Result (B a) F) : mapPayload (fun _ => id) p = p := by
  rcases p with ⟨a, result⟩
  cases result <;> rfl

theorem mapPayload_comp {A F : Type} {B D V : A → Type}
    (f : ∀ a, B a → D a) (g : ∀ a, D a → V a)
    (p : Σ a, core.result.Result (B a) F) :
    mapPayload g (mapPayload f p) = mapPayload (fun a => g a ∘ f a) p := by
  rcases p with ⟨a, result⟩
  cases result <;> rfl

theorem map_retain {A E F S : Type} {B D : A → Type}
    (f : ∀ a, B a → D a) (r : Computation A E S)
    (k : ∀ a, S → Computation (B a) F S) :
    retain r (fun a s => mapValue (f a) (k a s)) =
      mapValue (mapPayload f) (retain r k) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => rfl
    | Ok a =>
      simp only [retain_return]
      cases call : k a before with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

theorem mapPayload_leftInverse {A F : Type} {B D : A → Type}
    (f : ∀ a, B a → D a) (g : ∀ a, D a → B a)
    (inverse : ∀ a b, g a (f a b) = b) :
    Function.LeftInverse (mapPayload (F := F) g) (mapPayload f) := by
  rintro ⟨a, result⟩
  cases result with
  | Err _ => rfl
  | Ok b =>
    change (⟨a, .Ok (g a (f a b))⟩ : Σ a, core.result.Result (B a) F) = _
    rw [inverse a b]

/-- A fiberwise inverse recovers the complete result, including unsuccessful outcomes. -/
theorem map_retain_roundtrip {A E F S : Type} {B D : A → Type}
    (f : ∀ a, B a → D a) (g : ∀ a, D a → B a)
    (inverse : ∀ a b, g a (f a b) = b)
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) :
    mapValue (mapPayload g) (retain r (fun a s => mapValue (f a) (k a s))) =
      retain r k := by
  rw [map_retain, mapValue_comp]
  have same : mapPayload (F := F) g ∘ mapPayload f = id :=
    funext (mapPayload_leftInverse f g inverse)
  rw [same]
  cases retain r k with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

end MinervaExtract.ResultModel.State.Retained

/-- info: 'MinervaExtract.ResultModel.State.Retained.mapPayload' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.mapPayload

/-- info: 'MinervaExtract.ResultModel.State.Retained.mapPayload_id' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.mapPayload_id

/-- info: 'MinervaExtract.ResultModel.State.Retained.mapPayload_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.mapPayload_comp

/-- info: 'MinervaExtract.ResultModel.State.Retained.map_retain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.map_retain

/-- info: 'MinervaExtract.ResultModel.State.Retained.mapPayload_leftInverse' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.mapPayload_leftInverse

/-- info: 'MinervaExtract.ResultModel.State.Retained.map_retain_roundtrip' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Retained.map_retain_roundtrip

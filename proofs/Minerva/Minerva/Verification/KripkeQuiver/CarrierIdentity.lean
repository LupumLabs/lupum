import Mathlib.Logic.Function.Basic

/-! Conditional identity correspondence for live complete carriers. The native
    interface and reference targeting are premises, not extracted Rust models. -/

namespace Minerva.Verification.KripkeQuiver.CarrierIdentity

variable {Owner OtherOwner Location Ref Payload : Type}

/-- Only simultaneously relevant complete owners inhabit this partial world. -/
structure World (Owner Location : Type) where
  locate : Owner → Option Location
  separated : ∀ {left right location},
    locate left = some location → locate right = some location → left = right

/-- A supplied validity and thin-pointer comparison contract. -/
structure Native (Ref Location : Type) where
  valid : Ref → Prop
  address : Ref → Location
  guard : Ref → Ref → Bool
  guard_spec : ∀ left right, valid left → valid right →
    (guard left right = true ↔ address left = address right)

/-- Targeting is established independently of the membership answer. -/
structure Targets (world : World Owner Location) (native : Native Ref Location)
    (reference : Ref) (owner : Owner) : Prop where
  valid : native.valid reference
  location : world.locate owner = some (native.address reference)

theorem guard_true_iff (world : World Owner Location) (native : Native Ref Location)
    {left right : Ref} {leftOwner rightOwner : Owner}
    (leftTarget : Targets world native left leftOwner)
    (rightTarget : Targets world native right rightOwner) :
    native.guard left right = true ↔ leftOwner = rightOwner := by
  rw [native.guard_spec left right leftTarget.valid rightTarget.valid]
  constructor
  · intro addresses
    exact world.separated leftTarget.location (addresses ▸ rightTarget.location)
  · intro owners
    subst rightOwner
    exact Option.some.inj (leftTarget.location.symm.trans rightTarget.location)

theorem guard_false_iff (world : World Owner Location) (native : Native Ref Location)
    {left right : Ref} {leftOwner rightOwner : Owner}
    (leftTarget : Targets world native left leftOwner)
    (rightTarget : Targets world native right rightOwner) :
    native.guard left right = false ↔ leftOwner ≠ rightOwner := by
  have correct := guard_true_iff world native leftTarget rightTarget
  cases result : native.guard left right <;> simp_all

theorem guard_eq_owner [DecidableEq Owner]
    (world : World Owner Location) (native : Native Ref Location)
    {left right : Ref} {leftOwner rightOwner : Owner}
    (leftTarget : Targets world native left leftOwner)
    (rightTarget : Targets world native right rightOwner) :
    native.guard left right = decide (leftOwner = rightOwner) := by
  by_cases owners : leftOwner = rightOwner
  · simp [owners, (guard_true_iff world native leftTarget rightTarget).mpr owners]
  · simp [owners, (guard_false_iff world native leftTarget rightTarget).mpr owners]

/-- Existing live associations remain fixed; unrelated owners may be added. -/
def Extends (before after : World Owner Location) : Prop :=
  ∀ owner location, before.locate owner = some location → after.locate owner = some location

theorem Targets.extend {before after : World Owner Location} {native : Native Ref Location}
    {reference : Ref} {owner : Owner} (target : Targets before native reference owner)
    (frame : Extends before after) : Targets after native reference owner :=
  ⟨target.valid, frame owner _ target.location⟩

/-- Logical names can change without changing any live native target. -/
def Renames (before : World Owner Location) (after : World OtherOwner Location)
    (rename : Owner → OtherOwner) : Prop :=
  Function.Injective rename ∧
    ∀ owner location, before.locate owner = some location →
      after.locate (rename owner) = some location

theorem Targets.rename {before : World Owner Location} {after : World OtherOwner Location}
    {native : Native Ref Location} {reference : Ref} {owner : Owner}
    (target : Targets before native reference owner) {rename : Owner → OtherOwner}
    (names : Renames before after rename) : Targets after native reference (rename owner) :=
  ⟨target.valid, names.2 owner _ target.location⟩

theorem rename_membership [DecidableEq Owner] [DecidableEq OtherOwner]
    {rename : Owner → OtherOwner} (injective : Function.Injective rename)
    (left right : Owner) : decide (rename left = rename right) = decide (left = right) := by
  simp only [injective.eq_iff]

/-- Equal erasures cannot support two different deterministic observations. -/
theorem observation_not_factorable {Input Erased Observation : Type}
    (erase : Input → Erased) (observe : Input → Observation) (left right : Input)
    (same : erase left = erase right) (different : observe left ≠ observe right) :
    ¬ ∃ factor : Erased → Observation, ∀ input, factor (erase input) = observe input := by
  rintro ⟨factor, correct⟩
  exact different ((correct left).symm.trans ((congrArg factor same).trans (correct right)))

/-- A payload-only guard cannot accept an alias and reject an equal foreign owner. -/
theorem payload_guard_impossible (world : World Owner Location) (native : Native Ref Location)
    (payload : Ref → Payload) {left shared foreign : Ref} {owner otherOwner : Owner}
    (leftTarget : Targets world native left owner)
    (aliasTarget : Targets world native shared owner)
    (foreignTarget : Targets world native foreign otherOwner)
    (foreignOwner : owner ≠ otherOwner) (equalPayload : payload shared = payload foreign) :
    ¬ ∃ factor : Payload × Payload → Bool,
      ∀ pair : Ref × Ref, native.valid pair.1 → native.valid pair.2 →
        factor (payload pair.1, payload pair.2) = native.guard pair.1 pair.2 := by
  rintro ⟨factor, correct⟩
  have accepted := (guard_true_iff world native leftTarget aliasTarget).mpr rfl
  have refused := (guard_false_iff world native leftTarget foreignTarget).mpr foreignOwner
  have same := congrArg (fun value => factor (payload left, value)) equalPayload
  rw [correct (left, shared) leftTarget.valid aliasTarget.valid,
    correct (left, foreign) leftTarget.valid foreignTarget.valid, accepted, refused] at same
  cases same

end Minerva.Verification.KripkeQuiver.CarrierIdentity

/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_true_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_true_iff
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_false_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_false_iff
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_eq_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_eq_owner
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets.extend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets.extend
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets.rename
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.rename_membership' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.rename_membership
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.observation_not_factorable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.observation_not_factorable
/-- info: 'Minerva.Verification.KripkeQuiver.CarrierIdentity.payload_guard_impossible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CarrierIdentity.payload_guard_impossible

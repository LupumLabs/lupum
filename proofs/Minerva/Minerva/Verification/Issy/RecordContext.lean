import Minerva.Verification.Issy.Symbolic

/-!
Scalar type templates for the admitted owned-record profile. The inventory is
fixed during each judgment. Decoding Charon metadata into this syntax remains
an adapter obligation; these laws do not establish Rust execution correspondence.
-/

namespace Minerva.Verification.Issy.RecordContext

open Symbolic (Scalar)

inductive ScalarType (parameters : Nat) where
  | scalar : Scalar → ScalarType parameters
  | parameter : Fin parameters → ScalarType parameters

abbrev Substitution (source target : Nat) := Fin source → ScalarType target

def ScalarType.substitute {source target : Nat} (substitution : Substitution source target) :
    ScalarType source → ScalarType target
  | .scalar value => .scalar value
  | .parameter index => substitution index

def ScalarType.instantiate {parameters : Nat} (arguments : Fin parameters → Scalar) :
    ScalarType parameters → Scalar
  | .scalar value => value
  | .parameter index => arguments index

theorem ScalarType.substitute_identity {parameters : Nat} (type : ScalarType parameters) :
    type.substitute .parameter = type := by
  cases type <;> rfl

theorem ScalarType.substitute_composition {source middle target : Nat}
    (first : Substitution source middle) (second : Substitution middle target)
    (type : ScalarType source) :
    (type.substitute first).substitute second =
      type.substitute (fun index => (first index).substitute second) := by
  cases type <;> rfl

theorem ScalarType.instantiate_substitute {source target : Nat}
    (substitution : Substitution source target) (arguments : Fin target → Scalar)
    (type : ScalarType source) :
    (type.substitute substitution).instantiate arguments =
      type.instantiate (fun index => (substitution index).instantiate arguments) := by
  cases type <;> rfl

structure Inventory where
  declarations : Nat
  arity : Fin declarations → Nat
  permits : Scalar → Bool

/-- Arguments belong to the enclosing binder; declaration arity fixes their order and count. -/
inductive Field (inventory : Inventory) (parameters : Nat) where
  | scalar : ScalarType parameters → Field inventory parameters
  | record (declaration : Fin inventory.declarations) :
      (Fin (inventory.arity declaration) → ScalarType parameters) → Field inventory parameters

def Field.substitute {inventory : Inventory} {source target : Nat}
    (substitution : Substitution source target) : Field inventory source → Field inventory target
  | .scalar type => .scalar (type.substitute substitution)
  | .record declaration arguments =>
      .record declaration (fun index => (arguments index).substitute substitution)

def Field.instantiate {inventory : Inventory} {parameters : Nat}
    (arguments : Fin parameters → Scalar) (field : Field inventory parameters) : Field inventory 0 :=
  field.substitute (fun index => .scalar (arguments index))

abbrev Model (inventory : Inventory) :=
  (declaration : Fin inventory.declarations) → (Fin (inventory.arity declaration) → Scalar) → Type

def Field.denote {inventory : Inventory} {parameters : Nat}
    (model : Model inventory) (arguments : Fin parameters → Scalar) : Field inventory parameters → Type
  | .scalar type => (type.instantiate arguments).denote
  | .record declaration fields => model declaration (fun index => (fields index).instantiate arguments)

def fieldsDenote {inventory : Inventory} {parameters : Nat}
    (model : Model inventory) (arguments : Fin parameters → Scalar) :
    List (Field inventory parameters) → Type
  | [] => Unit
  | field :: rest => field.denote model arguments × fieldsDenote model arguments rest

theorem Field.substitute_identity {inventory : Inventory} {parameters : Nat}
    (field : Field inventory parameters) : field.substitute .parameter = field := by
  cases field with
  | scalar type => simp only [substitute, ScalarType.substitute_identity]
  | record declaration arguments =>
      simp only [substitute, ScalarType.substitute_identity]

theorem Field.substitute_composition {inventory : Inventory} {source middle target : Nat}
    (first : Substitution source middle) (second : Substitution middle target)
    (field : Field inventory source) :
    (field.substitute first).substitute second =
      field.substitute (fun index => (first index).substitute second) := by
  cases field with
  | scalar type => simp only [substitute, ScalarType.substitute_composition]
  | record declaration arguments =>
      simp only [substitute, ScalarType.substitute_composition]

theorem Field.denote_substitute {inventory : Inventory} {source target : Nat}
    (model : Model inventory) (substitution : Substitution source target)
    (arguments : Fin target → Scalar) (field : Field inventory source) :
    (field.substitute substitution).denote model arguments =
      field.denote model (fun index => (substitution index).instantiate arguments) := by
  cases field with
  | scalar type => simp only [substitute, denote, ScalarType.instantiate_substitute]
  | record declaration fields =>
      simp only [substitute, denote, ScalarType.instantiate_substitute]

theorem Field.nominal_identity {inventory : Inventory} {parameters : Nat}
    {left right : Fin inventory.declarations}
    {leftArguments : Fin (inventory.arity left) → ScalarType parameters}
    {rightArguments : Fin (inventory.arity right) → ScalarType parameters}
    (same : Field.record left leftArguments = Field.record right rightArguments) : left = right := by
  cases same
  rfl

inductive RawScalar where
  | scalar : Scalar → RawScalar
  | parameter : Nat → RawScalar

def RawScalar.Scoped (permits : Scalar → Bool) (parameters : Nat) : RawScalar → Prop
  | .scalar value => permits value = true
  | .parameter index => index < parameters

def RawScalar.check (permits : Scalar → Bool) (parameters : Nat) : RawScalar → Bool
  | .scalar value => permits value
  | .parameter index => decide (index < parameters)

theorem RawScalar.check_iff (permits : Scalar → Bool) (parameters : Nat) (type : RawScalar) :
    type.check permits parameters = true ↔ type.Scoped permits parameters := by
  cases type <;> simp [check, Scoped]

def RawScalar.elaborate (permits : Scalar → Bool) (parameters : Nat) :
    RawScalar → Option (ScalarType parameters)
  | .scalar value => if permits value then some (.scalar value) else none
  | .parameter index =>
      if bound : index < parameters then some (.parameter ⟨index, bound⟩) else none

theorem RawScalar.elaborate_iff (permits : Scalar → Bool) (parameters : Nat) (type : RawScalar) :
    (type.elaborate permits parameters).isSome = true ↔ type.Scoped permits parameters := by
  cases type with
  | scalar value => cases allowed : permits value <;> simp [elaborate, Scoped, allowed]
  | parameter index => by_cases bound : index < parameters <;> simp [elaborate, Scoped, bound]

def ScalarType.erase {parameters : Nat} : ScalarType parameters → RawScalar
  | .scalar value => .scalar value
  | .parameter index => .parameter index.val

theorem RawScalar.elaborate_preserves {permits : Scalar → Bool} {parameters : Nat}
    {raw : RawScalar} {type : ScalarType parameters}
    (accepted : raw.elaborate permits parameters = some type) : type.erase = raw := by
  cases raw with
  | scalar value =>
      cases allowed : permits value <;> simp [elaborate, allowed] at accepted
      subst type
      rfl
  | parameter index =>
      by_cases bound : index < parameters <;> simp [elaborate, bound] at accepted
      subst type
      rfl

inductive RawField where
  | scalar : RawScalar → RawField
  | record : Nat → List RawScalar → RawField

def Field.erase {inventory : Inventory} {parameters : Nat} : Field inventory parameters → RawField
  | .scalar type => .scalar type.erase
  | .record declaration arguments =>
      .record declaration.val (List.ofFn (fun index => (arguments index).erase))

def RawField.Scoped (inventory : Inventory) (parameters : Nat) : RawField → Prop
  | .scalar type => type.Scoped inventory.permits parameters
  | .record declaration arguments =>
      ∃ bound : declaration < inventory.declarations,
        arguments.length = inventory.arity ⟨declaration, bound⟩ ∧
        ∀ type ∈ arguments, type.Scoped inventory.permits parameters

def RawField.check (inventory : Inventory) (parameters : Nat) : RawField → Bool
  | .scalar type => type.check inventory.permits parameters
  | .record declaration arguments =>
      if bound : declaration < inventory.declarations then
        decide (arguments.length = inventory.arity ⟨declaration, bound⟩) &&
          arguments.all (RawScalar.check inventory.permits parameters)
      else false

theorem RawField.check_iff (inventory : Inventory) (parameters : Nat) (field : RawField) :
    field.check inventory parameters = true ↔ field.Scoped inventory parameters := by
  cases field with
  | scalar type => exact RawScalar.check_iff _ _ _
  | record declaration arguments =>
      by_cases bound : declaration < inventory.declarations <;>
        simp [check, Scoped, bound, List.all_eq_true, RawScalar.check_iff]

/-- Binder labels carry no assumptions in this homogeneous scalar judgment. -/
theorem RawField.scope_reuse {α β : Type} (inventory : Inventory)
    (left : List α) (right : List β) (same : left.length = right.length) (field : RawField) :
    field.Scoped inventory left.length ↔ field.Scoped inventory right.length := by
  rw [same]

theorem parameter_meaning_depends_on_substitution :
    (ScalarType.parameter (0 : Fin 1)).instantiate (fun _ => .bool) ≠
      (ScalarType.parameter (0 : Fin 1)).instantiate (fun _ => .u32) := by
  intro same
  cases same

theorem open_parameter_is_not_closed (permits : Scalar → Bool) :
    (RawScalar.parameter 0).elaborate permits 0 = none := rfl

/-- info: 'Minerva.Verification.Issy.RecordContext.ScalarType.substitute_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.ScalarType.substitute_identity

/-- info: 'Minerva.Verification.Issy.RecordContext.ScalarType.substitute_composition' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.ScalarType.substitute_composition

/-- info: 'Minerva.Verification.Issy.RecordContext.ScalarType.instantiate_substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.ScalarType.instantiate_substitute

/-- info: 'Minerva.Verification.Issy.RecordContext.Field.substitute_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.Field.substitute_identity

/-- info: 'Minerva.Verification.Issy.RecordContext.Field.substitute_composition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.Field.substitute_composition

/-- info: 'Minerva.Verification.Issy.RecordContext.Field.denote_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.Field.denote_substitute

/-- info: 'Minerva.Verification.Issy.RecordContext.Field.nominal_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.Field.nominal_identity

/-- info: 'Minerva.Verification.Issy.RecordContext.RawScalar.check_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.RawScalar.check_iff

/-- info: 'Minerva.Verification.Issy.RecordContext.RawScalar.elaborate_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.RawScalar.elaborate_iff

/-- info: 'Minerva.Verification.Issy.RecordContext.RawScalar.elaborate_preserves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.RawScalar.elaborate_preserves

/-- info: 'Minerva.Verification.Issy.RecordContext.RawField.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.RawField.check_iff

/-- info: 'Minerva.Verification.Issy.RecordContext.RawField.scope_reuse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.RawField.scope_reuse

/-- info: 'Minerva.Verification.Issy.RecordContext.parameter_meaning_depends_on_substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.parameter_meaning_depends_on_substitution

/-- info: 'Minerva.Verification.Issy.RecordContext.open_parameter_is_not_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordContext.open_parameter_is_not_closed

end Minerva.Verification.Issy.RecordContext

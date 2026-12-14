import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic

/-!
# Lexical resolution in finite component forests

This is static name resolution for component expressions, not the dynamic
name-passing calculus in `Process.Scoped`. Local lookup supplies the first
matching declaration's index; following a parent is permitted only on a miss.
The decreasing parent field states the obligation discharged by validation.
Correspondence with the Rust resolver remains a separate source theorem.
-/

namespace Minerva.Process.Lexical

/-- Validated finite scope identifiers, in parent-before-child order. -/
structure Forest (size : ℕ) where
  parent : Fin size → Option (Fin size)
  decreases : ∀ scope ancestor, parent scope = some ancestor → ancestor.val < scope.val

variable {size : ℕ}

/-- Reflexive ancestry follows only the declared parent edges. -/
inductive Ancestor (forest : Forest size) : Fin size → Fin size → Prop
  | self (scope) : Ancestor forest scope scope
  | parent {scope next target} : forest.parent scope = some next →
      Ancestor forest next target → Ancestor forest scope target

/-- A resolution derivation records every intervening local miss. -/
inductive Resolves (forest : Forest size) (hits : Fin size → Option ℕ) :
    Fin size → Fin size × ℕ → Prop
  | here {scope index} : hits scope = some index → Resolves forest hits scope (scope, index)
  | outer {scope next result} : hits scope = none → forest.parent scope = some next →
      Resolves forest hits next result → Resolves forest hits scope result

/-- The finite forest justifies termination without fuel or a visited set. -/
def resolve (forest : Forest size) (hits : Fin size → Option ℕ)
    (scope : Fin size) : Option (Fin size × ℕ) :=
  match hits scope with
  | some index => some (scope, index)
  | none => match _edge : forest.parent scope with
    | none => none
    | some next => resolve forest hits next
termination_by scope.val
decreasing_by exact forest.decreases _ _ (by assumption)

theorem resolve_here (forest : Forest size) (hits : Fin size → Option ℕ)
    (scope : Fin size) (index : ℕ) (hit : hits scope = some index) :
    resolve forest hits scope = some (scope, index) := by
  rw [resolve, hit]

private theorem derivation_sound {forest : Forest size} {hits : Fin size → Option ℕ}
    {scope result} (derivation : Resolves forest hits scope result) :
    resolve forest hits scope = some result := by
  induction derivation with
  | here hit => exact resolve_here _ _ _ _ hit
  | outer miss edge _ ih => rw [resolve, miss, edge]; exact ih

/-- Exact nearest-hit semantics, including the local index. -/
theorem resolve_iff (forest : Forest size) (hits : Fin size → Option ℕ)
    (scope : Fin size) (result : Fin size × ℕ) :
    resolve forest hits scope = some result ↔ Resolves forest hits scope result := by
  constructor
  · intro found
    unfold resolve at found
    split at found
    · rename_i index hit
      cases Option.some.inj found
      exact .here hit
    · rename_i miss
      split at found
      · contradiction
      · rename_i next edge
        exact .outer miss edge ((resolve_iff forest hits next result).mp found)
  · exact derivation_sound
termination_by scope.val
decreasing_by exact forest.decreases _ _ (by assumption)

private theorem derivation_origin {forest : Forest size} {hits : Fin size → Option ℕ}
    {scope result} (derivation : Resolves forest hits scope result) :
    Ancestor forest scope result.1 ∧ hits result.1 = some result.2 := by
  induction derivation with
  | here hit => exact ⟨.self _, hit⟩
  | outer _ edge _ ih => exact ⟨.parent edge ih.1, ih.2⟩

/-- A successful result is an ancestor with a matching declaration. -/
theorem resolved_origin {forest : Forest size} {hits : Fin size → Option ℕ}
    {scope target index} (found : resolve forest hits scope = some (target, index)) :
    Ancestor forest scope target ∧ hits target = some index := by
  exact derivation_origin ((resolve_iff forest hits scope (target, index)).mp found)

/-- Changes outside the ancestor chain cannot affect this lookup. -/
theorem resolve_agrees (forest : Forest size) (left right : Fin size → Option ℕ)
    (scope : Fin size)
    (same : ∀ target, Ancestor forest scope target → left target = right target) :
    resolve forest left scope = resolve forest right scope := by
  rw [resolve, resolve, same scope (.self _)]
  split
  · rfl
  · split
    · rfl
    · rename_i next edge
      apply resolve_agrees forest left right next
      intro target ancestry
      exact same target (.parent edge ancestry)
termination_by scope.val
decreasing_by exact forest.decreases _ _ (by assumption)

/-- The local declaration table preserves exact name equality and first position. -/
def lookup {Name : Type*} [DecidableEq Name] (names : List Name) (needle : Name) : Option ℕ :=
  names.findIdx? (fun entry => decide (entry = needle))

theorem lookup_first {Name : Type*} [DecidableEq Name] (names : List Name)
    (needle : Name) (index : ℕ) :
    lookup names needle = some index ↔ ∃ h : index < names.length,
      names[index] = needle ∧ ∀ i, (hi : i < index) → names[i]'(by omega) ≠ needle := by
  simp [lookup, List.findIdx?_eq_some_iff_getElem]

theorem lookup_none {Name : Type*} [DecidableEq Name] (names : List Name) (needle : Name) :
    lookup names needle = none ↔ needle ∉ names := by
  simp only [lookup, List.findIdx?_eq_none_iff, decide_eq_false_iff_not]
  constructor
  · intro misses member
    exact misses needle member rfl
  · intro absent entry member equal
    exact absent (equal ▸ member)

/-- Injective renaming preserves the first index, not just membership. -/
theorem lookup_rename {Name Other : Type*} [DecidableEq Name] [DecidableEq Other]
    (rename : Name → Other) (injective : Function.Injective rename)
    (names : List Name) (needle : Name) :
    lookup (names.map rename) (rename needle) = lookup names needle := by
  induction names with
  | nil => rfl
  | cons entry rest ih =>
    simp only [lookup, List.map_cons, List.findIdx?_cons] at ih ⊢
    simp only [injective.eq_iff, ih]

/-- A finite encoding need only preserve the comparisons made by this query. -/
theorem lookup_encode {Name Symbol : Type*} [DecidableEq Name] [DecidableEq Symbol]
    (names : List Name) (needle : Name) (encode : Name → Symbol) (code : Symbol)
    (faithful : ∀ entry ∈ names, encode entry = code ↔ entry = needle) :
    lookup (names.map encode) code = lookup names needle := by
  induction names with
  | nil => rfl
  | cons entry rest ih =>
    have head := faithful entry (by simp)
    have tail : ∀ entry ∈ rest, encode entry = code ↔ entry = needle := by
      intro entry member
      exact faithful entry (by simp [member])
    simp only [lookup, List.map_cons, List.findIdx?_cons]
    simp only [head]
    have rest_eq := ih tail
    simpa only [lookup] using congrArg (fun result =>
      if decide (entry = needle) then some 0 else result.map (fun i => i + 1)) rest_eq

/-- Preserve exact resolution using only comparisons in the visible ancestor chain.
The code can come from a partial interner; names outside this query are irrelevant. -/
theorem resolve_encode {Name Symbol : Type*} [DecidableEq Name] [DecidableEq Symbol]
    (forest : Forest size) (names : Fin size → List Name) (needle : Name)
    (encode : Name → Symbol) (code : Symbol) (scope : Fin size)
    (faithful : ∀ target, Ancestor forest scope target →
      ∀ entry ∈ names target, encode entry = code ↔ entry = needle) :
    resolve forest (fun s => lookup ((names s).map encode) code) scope =
      resolve forest (fun s => lookup (names s) needle) scope := by
  apply resolve_agrees
  intro target ancestry
  exact lookup_encode (names target) needle encode code (faithful target ancestry)

/-- Uniform injective renaming preserves the complete resolved coordinate. -/
theorem resolve_rename {Name Other : Type*} [DecidableEq Name] [DecidableEq Other]
    (forest : Forest size) (names : Fin size → List Name) (needle : Name)
    (rename : Name → Other) (injective : Function.Injective rename) (scope : Fin size) :
    resolve forest (fun s => lookup ((names s).map rename) (rename needle)) scope =
      resolve forest (fun s => lookup (names s) needle) scope := by
  apply resolve_agrees
  intro target _
  exact lookup_rename rename injective (names target) needle

/-- Kind acceptance inspects the already selected declaration. -/
def checkSort {Kind : Type*} [DecidableEq Kind] (sorts : Fin size → ℕ → Kind)
    (expected : Kind) (result : Option (Fin size × ℕ)) : Option (Fin size × ℕ) :=
  result.bind fun coordinate =>
    if sorts coordinate.1 coordinate.2 = expected then some coordinate else none

/-- A wrong-sort local hit cannot fall through to a compatible outer name. -/
theorem reject_shadow {Kind : Type*} [DecidableEq Kind]
    (forest : Forest size) (hits : Fin size → Option ℕ) (sorts : Fin size → ℕ → Kind)
    (scope : Fin size) (index : ℕ) (expected : Kind)
    (hit : hits scope = some index) (wrong : sorts scope index ≠ expected) :
    checkSort sorts expected (resolve forest hits scope) = none := by
  rw [resolve_here forest hits scope index hit]
  simp [checkSort, wrong]

end Minerva.Process.Lexical

/-- info: 'Minerva.Process.Lexical.resolve_here' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolve_here

/-- info: 'Minerva.Process.Lexical.resolve_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolve_iff

/-- info: 'Minerva.Process.Lexical.resolved_origin' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolved_origin

/-- info: 'Minerva.Process.Lexical.resolve_agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolve_agrees

/-- info: 'Minerva.Process.Lexical.lookup_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.lookup_first

/-- info: 'Minerva.Process.Lexical.lookup_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.lookup_none

/-- info: 'Minerva.Process.Lexical.lookup_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.lookup_rename

/-- info: 'Minerva.Process.Lexical.resolve_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolve_rename

/-- info: 'Minerva.Process.Lexical.reject_shadow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.reject_shadow

/-- info: 'Minerva.Process.Lexical.lookup_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.lookup_encode
/-- info: 'Minerva.Process.Lexical.resolve_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Lexical.resolve_encode

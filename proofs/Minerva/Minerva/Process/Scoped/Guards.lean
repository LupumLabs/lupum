import Minerva.Process.Scoped.Basic

/-!
# Immediate guards from immutable syntax

Restrictions and parallel composition inherit the enclosing guard. Every
occurrence supplies the guard for its own continuation, including silent prefixes.
-/

namespace Minerva.Process.Scoped

def Process.guarded {n : ℕ} (guard : Option Prefix) : Process n → Multiset (Prefix × Option Prefix)
  | .zero => 0
  | .parallel left right => left.guarded guard + right.guarded guard
  | .restrict _ body => body.guarded guard
  | .silent id body => (.silent id, guard) ::ₘ body.guarded (some (.silent id))
  | .output id _ _ body => (.output id, guard) ::ₘ body.guarded (some (.output id))
  | .input id _ body => (.input id, guard) ::ₘ body.guarded (some (.input id))

theorem Process.guarded_prefixes {n : ℕ} (process : Process n) (guard : Option Prefix) :
    (process.guarded guard).map Prod.fst = process.prefixes := by
  induction process generalizing guard with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [guarded, prefixes, ihLeft, ihRight]
  | restrict origin body ih => exact ih _
  | silent id body ih => simp [guarded, prefixes, ih]
  | output id subject payload body ih => simp [guarded, prefixes, ih]
  | input id subject body ih => simp [guarded, prefixes, ih]

theorem Process.guarded_member {n : ℕ} {process : Process n} {guard parent : Option Prefix}
    {occurrence : Prefix} (member : (occurrence, parent) ∈ process.guarded guard) :
    occurrence ∈ process.prefixes := by
  rw [← process.guarded_prefixes guard]
  exact Multiset.mem_map.mpr ⟨(occurrence, parent), member, rfl⟩

theorem Process.guarded_exists {n : ℕ} {process : Process n} {guard : Option Prefix}
    {occurrence : Prefix} (member : occurrence ∈ process.prefixes) :
    ∃ parent, (occurrence, parent) ∈ process.guarded guard := by
  rw [← process.guarded_prefixes guard] at member
  obtain ⟨⟨occurrence', parent⟩, member, equal⟩ := Multiset.mem_map.mp member
  exact ⟨parent, equal ▸ member⟩

theorem Process.guarded_unique {n : ℕ} {process : Process n} {guard first second : Option Prefix}
    {occurrence : Prefix} (unique : process.prefixes.Nodup)
    (left : (occurrence, first) ∈ process.guarded guard)
    (right : (occurrence, second) ∈ process.guarded guard) : first = second := by
  have mapped : ((process.guarded guard).map Prod.fst).Nodup :=
    (process.guarded_prefixes guard).symm ▸ unique
  have same := Multiset.inj_on_of_nodup_map mapped _ left _ right rfl
  exact congrArg Prod.snd same

theorem Process.guarded_parent {n : ℕ} {process : Process n} {guard : Option Prefix}
    {occurrence parent : Prefix} (member : (occurrence, some parent) ∈ process.guarded guard) :
    parent ∈ process.prefixes ∨ guard = some parent := by
  induction process generalizing guard with
  | zero => simp [guarded] at member
  | parallel left right ihLeft ihRight =>
      rcases Multiset.mem_add.mp member with member | member
      · exact (ihLeft member).imp (fun h => Multiset.mem_add.mpr (Or.inl h)) id
      · exact (ihRight member).imp (fun h => Multiset.mem_add.mpr (Or.inr h)) id
  | restrict origin body ih => exact ih member
  | silent id body ih =>
      rcases Multiset.mem_cons.mp member with same | member
      · exact Or.inr (congrArg Prod.snd same).symm
      · rcases ih member with inside | same
        · exact Or.inl (Multiset.mem_cons_of_mem inside)
        · exact Or.inl (Multiset.mem_cons.mpr (Or.inl (Option.some.inj same).symm))
  | output id subject payload body ih =>
      rcases Multiset.mem_cons.mp member with same | member
      · exact Or.inr (congrArg Prod.snd same).symm
      · rcases ih member with inside | same
        · exact Or.inl (Multiset.mem_cons_of_mem inside)
        · exact Or.inl (Multiset.mem_cons.mpr (Or.inl (Option.some.inj same).symm))
  | input id subject body ih =>
      rcases Multiset.mem_cons.mp member with same | member
      · exact Or.inr (congrArg Prod.snd same).symm
      · rcases ih member with inside | same
        · exact Or.inl (Multiset.mem_cons_of_mem inside)
        · exact Or.inl (Multiset.mem_cons.mpr (Or.inl (Option.some.inj same).symm))

theorem Source.guard_exists_unique (source : Source) {occurrence : Prefix}
    (member : occurrence ∈ source.process.prefixes) :
    ∃! parent, (occurrence, parent) ∈ source.process.guarded none := by
  obtain ⟨parent, guarded⟩ := Process.guarded_exists (guard := none) member
  exact ⟨parent, guarded, fun _ other => Process.guarded_unique source.prefixes_unique other guarded⟩

theorem Source.guard_internal (source : Source) {occurrence parent : Prefix}
    (member : (occurrence, some parent) ∈ source.process.guarded none) :
    parent ∈ source.process.prefixes := by
  exact (Process.guarded_parent member).resolve_right (by simp)

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.Process.guarded_prefixes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.guarded_prefixes

/-- info: 'Minerva.Process.Scoped.Process.guarded_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.guarded_member

/-- info: 'Minerva.Process.Scoped.Process.guarded_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.guarded_exists

/-- info: 'Minerva.Process.Scoped.Process.guarded_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.guarded_unique

/-- info: 'Minerva.Process.Scoped.Process.guarded_parent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.guarded_parent

/-- info: 'Minerva.Process.Scoped.Source.guard_exists_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.guard_exists_unique

/-- info: 'Minerva.Process.Scoped.Source.guard_internal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.guard_internal

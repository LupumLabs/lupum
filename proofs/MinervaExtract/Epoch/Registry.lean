/- Candidate-registry invariants over the generated Epoch model. -/
import Epoch.Proofs
import Epoch.CollectionInvariant

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Epoch.Registry

abbrev Address := minerva.metis.epoch.gate.EpochAddress
abbrev Candidate := minerva.metis.epoch.state.CandidateState
abbrev Candidates := minerva.metis.epoch.state.Candidates

/-- A registry entry is stored under its declaration's address. -/
def EntryValid (entry : Address × Candidate) : Prop :=
  entry.1 = entry.2.declaration.address

/-- The representation invariant enforced by the private Rust registry. -/
def Valid (candidates : Candidates) : Prop :=
  ∀ entry ∈ candidates.by_address.entries, EntryValid entry

/-- The generated empty constructor establishes the registry invariant. -/
theorem new_valid (candidates : Candidates)
    (result : minerva.metis.epoch.state.Candidates.new = ok candidates) :
    Valid candidates := by
  unfold minerva.metis.epoch.state.Candidates.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new at result
  simp at result
  subst candidates
  simp [Valid]

/-- Every generated insertion preserves key/declaration agreement. -/
theorem insert_valid (before after : Candidates)
    (declaration : minerva.metis.epoch.record.Declaration)
    (adoptions : minerva.metis.epoch.state.Round)
    (valid : Valid before)
    (result : minerva.metis.epoch.state.Candidates.insert
      before declaration adoptions = ok after) :
    Valid after := by
  unfold minerva.metis.epoch.state.Candidates.insert
    minerva.metis.epoch.record.Declaration.impl.address at result
  simp only [bind_tc_ok] at result
  generalize insertEq : alloc.collections.btree.map.BTreeMap.insert
      core.core.clone.CloneGlobal
      minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
      before.by_address declaration.address
      ({ declaration, adoptions } : Candidate) = inserted at result
  cases inserted with
  | fail error => simp at result
  | div => simp at result
  | ok pair =>
      rcases pair with ⟨old, output⟩
      simp at result
      cases result
      exact CollectionInvariant.insert_preserves
        minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
        before.by_address declaration.address { declaration, adoptions }
        EntryValid valid (by rfl) old output insertEq

/-- Fresh singleton construction establishes key/declaration agreement. -/
theorem one_valid (declaration : minerva.metis.epoch.record.Declaration)
    (adoptions : minerva.metis.epoch.state.Round) (candidates : Candidates)
    (result : minerva.metis.epoch.state.Candidates.one declaration adoptions =
      ok candidates) :
    Valid candidates := by
  unfold minerva.metis.epoch.state.Candidates.one at result
  generalize newEq : minerva.metis.epoch.state.Candidates.new = fresh at result
  cases fresh with
  | fail error => simp at result
  | div => simp at result
  | ok fresh =>
      exact insert_valid fresh candidates declaration adoptions
        (new_valid fresh newEq) result

/-- Generated removal preserves every surviving key/declaration pair. -/
theorem remove_valid (before after : Candidates) (address : Address)
    (valid : Valid before)
    (result : minerva.metis.epoch.state.Candidates.remove before address =
      ok after) :
    Valid after := by
  unfold minerva.metis.epoch.state.Candidates.remove at result
  generalize removeEq : alloc.collections.btree.map.BTreeMap.remove
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Address)
      minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
      minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
      before.by_address address = removed at result
  cases removed with
  | fail error => simp at result
  | div => simp at result
  | ok pair =>
      rcases pair with ⟨old, output⟩
      simp at result
      cases result
      exact CollectionInvariant.remove_preserves
        (core.borrow.Borrow.Blanket Address)
        minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
        minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
        before.by_address address EntryValid valid old output removeEq

/-- Adoption reports update only the paired round, preserving the registry
    key and declaration of every candidate. -/
theorem fold_adoption_valid (before after : Candidates) (address : Address)
    (station : Std.U32) (report : minerva.metis.version_vector.VersionVector)
    (folded : Option (core.result.Result Unit
      minerva.metis.stability.unknown.UnknownStation))
    (valid : Valid before)
    (result : minerva.metis.epoch.state.Candidates.fold_adoption
      before address station report = ok (folded, after)) :
    Valid after := by
  unfold minerva.metis.epoch.state.Candidates.fold_adoption at result
  unfold alloc.collections.btree.map.BTreeMap.get_mut at result
  generalize seekEq : Epoch.CollectionModel.seekBorrowed
      (core.borrow.Borrow.Blanket Address)
      minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd address
      before.by_address.entries = sought at result
  cases sought with
  | fail error => simp at result
  | div => simp at result
  | ok parts =>
      rcases parts with ⟨preceding, found, following⟩
      cases found with
      | none =>
          simp at result
          rcases result with ⟨rfl, rfl⟩
          exact valid
      | some entry =>
          rcases entry with ⟨key, candidate⟩
          simp at result
          generalize roundEq : minerva.metis.epoch.state.Round.fold
              candidate.adoptions station report = roundResult at result
          cases roundResult with
          | fail error => simp at result
          | div => simp at result
          | ok pair =>
              rcases pair with ⟨foldResult, updatedRound⟩
              simp at result
              rcases result with ⟨rfl, rfl⟩
              have preserved := CollectionInvariant.seekBorrowed_preserves
                (core.borrow.Borrow.Blanket Address)
                minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd address
                EntryValid before.by_address.entries preceding following
                (some (key, candidate)) valid seekEq
              intro current member
              simp only [List.mem_append, List.mem_cons] at member
              rcases member with member | rfl | member
              · exact preserved.1 current member
              · have held : EntryValid (key, candidate) := by
                  exact preserved.2.1 (key, candidate) (by simp)
                exact held
              · exact preserved.2.2 current member

/-- The generated registry mutations that retain a live candidate registry. -/
inductive Mutation : Candidates → Candidates → Prop where
  | insert (before after : Candidates)
      (declaration : minerva.metis.epoch.record.Declaration)
      (adoptions : minerva.metis.epoch.state.Round)
      (result : minerva.metis.epoch.state.Candidates.insert
        before declaration adoptions = ok after) :
      Mutation before after
  | foldAdoption (before after : Candidates) (address : Address)
      (station : Std.U32)
      (report : minerva.metis.version_vector.VersionVector)
      (folded : Option (core.result.Result Unit
        minerva.metis.stability.unknown.UnknownStation))
      (result : minerva.metis.epoch.state.Candidates.fold_adoption
        before address station report = ok (folded, after)) :
      Mutation before after
  | remove (before after : Candidates) (address : Address)
      (result : minerva.metis.epoch.state.Candidates.remove before address =
        ok after) :
      Mutation before after

/-- A finite sequence of generated registry mutations. -/
inductive Reachable : Candidates → Candidates → Prop where
  | refl (candidates : Candidates) : Reachable candidates candidates
  | step {start before after : Candidates} :
      Reachable start before → Mutation before after → Reachable start after

/-- Every generated registry mutation preserves key/declaration agreement. -/
theorem mutation_valid {before after : Candidates}
    (mutation : Mutation before after) (valid : Valid before) :
    Valid after := by
  cases mutation with
  | insert declaration adoptions result =>
      exact insert_valid before after declaration adoptions valid result
  | foldAdoption address station report folded result =>
      exact fold_adoption_valid before after address station report folded
        valid result
  | remove address result => exact remove_valid before after address valid result

/-- Key/declaration agreement is inductive over every finite generated
    registry history. -/
theorem reachable_valid {start after : Candidates}
    (reachable : Reachable start after) (valid : Valid start) : Valid after := by
  induction reachable with
  | refl => exact valid
  | step reachable mutation ih => exact mutation_valid mutation ih

end Epoch.Registry

/-! The invariant layer reaches no generated external beyond the executable
    finite-collection models. -/

/-- info: 'Epoch.Registry.new_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.new_valid

/-- info: 'Epoch.Registry.insert_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.insert_valid

/-- info: 'Epoch.Registry.one_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.one_valid

/-- info: 'Epoch.Registry.remove_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.remove_valid

/-- info: 'Epoch.Registry.fold_adoption_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.fold_adoption_valid

/-- info: 'Epoch.Registry.mutation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.mutation_valid

/-- info: 'Epoch.Registry.reachable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Registry.reachable_valid

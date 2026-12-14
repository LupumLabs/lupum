import Minerva.Process.Scoped.Assembly
import Minerva.Process.Scoped.ZipperSubstitution
import Minerva.Process.Scoped.Support

/-!
# Canonical public-interface instantiation

Each formal interface resolves through a total map into one declared public
interface. Maps may identify parameters or omit public entries. Normalization
retains all declared allocation and every raw event, including actual payloads.
It compares already resolved names, not arbitrary identification of origins.
-/

namespace Minerva.Process.Scoped.AssemblyInstantiation

variable {n m k : ℕ} (pub : Environment k) (component : Process n) (peer : Process m)
  (componentMap : Fin n → Fin k) (peerMap : Fin m → Fin k)

/-- The original syntax resolved through the shared canonical interface. -/
def initialCut : Zipper.Cut :=
  let left := expose component (pub ∘ componentMap)
  let right := expose peer (pub ∘ peerMap)
  ⟨left.active, right.active, Assembly.publicOrigins pub + left.allocated + right.allocated⟩

/-- Parameter aliases do not add prefix or restriction occurrences. -/
theorem valid_iff :
    Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap) ↔
      Function.Injective pub ∧ (component.prefixes + peer.prefixes).Nodup ∧
        (component.origins + peer.origins).Nodup ∧
        Disjoint (Assembly.publicOrigins pub) (component.origins + peer.origins) := by
  constructor
  · intro h
    exact ⟨h.public_injective,
      by simpa only [Process.substitute_prefixes] using h.prefixes_unique,
      by simpa only [Process.substitute_origins] using h.origins_unique,
      by simpa only [Process.substitute_origins] using h.public_private⟩
  · rintro ⟨publicInjective, prefixUnique, privateUnique, disjoint⟩
    exact ⟨publicInjective,
      by simpa only [Process.substitute_prefixes] using prefixUnique,
      by simpa only [Process.substitute_origins] using privateUnique,
      by simpa only [Process.substitute_origins] using disjoint⟩

/-- Inventory admission is independent of the chosen parameter maps. -/
theorem valid_map_iff (otherComponentMap : Fin n → Fin k) (otherPeerMap : Fin m → Fin k) :
    Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap) ↔
      Assembly.Valid pub (component.substitute otherComponentMap) (peer.substitute otherPeerMap) := by
  rw [valid_iff, valid_iff]

theorem initial_corresponds :
    Zipper.Cut.Corresponds (initialCut pub component peer componentMap peerMap)
      (Assembly.initialCut pub (component.substitute componentMap) (peer.substitute peerMap)) := by
  have left := expose_corresponds (component.substitute_corresponds componentMap pub)
  have right := expose_corresponds (peer.substitute_corresponds peerMap pub)
  refine ⟨left.1, right.1, ?_⟩
  simp only [initialCut, Assembly.initialCut]
  rw [left.2, right.2]

/-- Even unused canonical public names remain allocated and known. -/
theorem initial_known : (initialCut pub component peer componentMap peerMap).erase.Known := by
  have leftKnown : Environment.Known (pub ∘ componentMap) (Assembly.publicOrigins pub) := by
    intro i
    exact (Assembly.mem_publicOrigins pub _).mpr ⟨componentMap i, rfl⟩
  have rightKnown : Environment.Known (pub ∘ peerMap) (Assembly.publicOrigins pub) := by
    intro i
    exact (Assembly.mem_publicOrigins pub _).mpr ⟨peerMap i, rfl⟩
  intro closure member
  change closure ∈ (expose component (pub ∘ componentMap)).active +
    (expose peer (pub ∘ peerMap)).active at member
  change closure.Known (Assembly.publicOrigins pub +
    (expose component (pub ∘ componentMap)).allocated +
    (expose peer (pub ∘ peerMap)).allocated)
  rcases Multiset.mem_add.mp member with member | member
  · apply Closure.known_mono
      (expose_known component _ _ leftKnown closure member)
    intro origin allocated
    exact Multiset.mem_add.mpr (Or.inl allocated)
  · apply Closure.known_mono
      (expose_known peer _ _ rightKnown closure member)
    intro origin allocated
    rcases Multiset.mem_add.mp allocated with publicMember | privateMember
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl publicMember)))
    · exact Multiset.mem_add.mpr (Or.inr privateMember)

theorem initial_prefixes :
    (initialCut pub component peer componentMap peerMap).erase.prefixes =
      component.prefixes + peer.prefixes := by
  simp only [initialCut, Zipper.Cut.erase, State.prefixes, Multiset.add_bind]
  change (expose component (pub ∘ componentMap)).prefixes +
    (expose peer (pub ∘ peerMap)).prefixes = _
  rw [expose_prefixes, expose_prefixes]

theorem initial_origin_inventory :
    (initialCut pub component peer componentMap peerMap).erase.originInventory =
      Assembly.publicOrigins pub + component.origins + peer.origins := by
  calc
    _ = Assembly.publicOrigins pub +
        (expose component (pub ∘ componentMap)).originInventory +
        (expose peer (pub ∘ peerMap)).originInventory := by
      simp only [initialCut, Zipper.Cut.erase, State.originInventory, Multiset.add_bind]
      ac_rfl
    _ = _ := by rw [expose_origin_inventory, expose_origin_inventory]

variable (h : Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap))

/-- Every original event word reaches a corresponding endpoint of the admitted source. -/
theorem path_to_source {events : List Zipper.Event} {after : Zipper.Cut}
    (path : Zipper.system.Path events (initialCut pub component peer componentMap peerMap) after) :
    ∃ next, system.Path (events.map Zipper.Event.action)
      (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).initial
      next.erase ∧ Zipper.Cut.Corresponds after next := by
  obtain ⟨next, normalized, related⟩ :=
    (initial_corresponds pub component peer componentMap peerMap).path path
  refine ⟨next, ?_, related⟩
  rw [Assembly.source_initial]
  exact Zipper.erase_path normalized

/-- Lift a selected source path while retaining its concrete endpoint relation. -/
theorem source_path_lift {word : List Action} {after : State}
    (path : system.Path word
      (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).initial
      after) :
    ∃ events next, events.map Zipper.Event.action = word ∧
      Zipper.system.Path events (initialCut pub component peer componentMap peerMap) next ∧
      State.Corresponds next.erase after := by
  obtain ⟨events, normalized, labels, normalizedPath, endpoint⟩ :=
    (Assembly.path_iff pub _ _ h word after).mp path
  obtain ⟨next, originalPath, related⟩ :=
    (initial_corresponds pub component peer componentMap peerMap).symm.path normalizedPath
  exact ⟨events, next, labels, originalPath, endpoint ▸ related.symm.erase⟩

/-- Finite raw words agree; corresponding representations need not be equal states. -/
theorem source_words_iff (word : List Action) :
    (∃ after, system.Path word
      (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).initial
      after) ↔
      ∃ events after, events.map Zipper.Event.action = word ∧
        Zipper.system.Path events (initialCut pub component peer componentMap peerMap) after := by
  constructor
  · rintro ⟨after, path⟩
    obtain ⟨events, next, labels, original, _⟩ :=
      source_path_lift pub component peer componentMap peerMap h path
    exact ⟨events, next, labels, original⟩
  · rintro ⟨events, after, labels, path⟩
    obtain ⟨next, normalized, _⟩ :=
      path_to_source pub component peer componentMap peerMap h path
    exact ⟨next.erase, labels ▸ normalized⟩

theorem initial_readiness :
    (initialCut pub component peer componentMap peerMap).erase.readiness =
      (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).initial.readiness := by
  rw [Assembly.source_initial]
  exact (initial_corresponds pub component peer componentMap peerMap).readiness

theorem initial_terminal_iff :
    Zipper.system.Terminal (initialCut pub component peer componentMap peerMap) ↔
      system.Terminal
        (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).initial := by
  rw [Assembly.source_initial,
    (initial_corresponds pub component peer componentMap peerMap).terminal_iff,
    Zipper.terminal_iff]

variable {pub component peer componentMap peerMap}

/-- Knowledge follows from its own initial inventory premise across all raw steps. -/
theorem run_known {events : List Zipper.Event} {after : Zipper.Cut}
    (path : Zipper.system.Path events (initialCut pub component peer componentMap peerMap) after) :
    after.erase.Known :=
  path_known (Zipper.erase_path path) (initial_known pub component peer componentMap peerMap)

theorem run_allocated_unique
    (h : Assembly.Valid pub (component.substitute componentMap) (peer.substitute peerMap))
    {events : List Zipper.Event} {after : Zipper.Cut}
    (path : Zipper.system.Path events (initialCut pub component peer componentMap peerMap) after) :
    after.allocated.Nodup := by
  obtain ⟨next, normalized, related⟩ :=
    path_to_source pub component peer componentMap peerMap h path
  have unique :=
    (Assembly.source pub (component.substitute componentMap) (peer.substitute peerMap) h).run_invariants
      normalized |>.2.2.2.2.1
  exact related.2.2.symm ▸ unique

end Minerva.Process.Scoped.AssemblyInstantiation

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.valid_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.valid_iff

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.valid_map_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.valid_map_iff

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_corresponds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_corresponds

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_known

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_prefixes

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_origin_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_origin_inventory

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.path_to_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.path_to_source

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.source_path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.source_path_lift

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.source_words_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.source_words_iff

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_readiness

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.initial_terminal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.initial_terminal_iff

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.run_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.run_known

/-- info: 'Minerva.Process.Scoped.AssemblyInstantiation.run_allocated_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AssemblyInstantiation.run_allocated_unique

import Minerva.Process.Deadlock.Join
import Mathlib.Data.List.Nodup

/-!
# Indexed join occurrences

Each site records one actual join in a finite script family. Positions count
every operation, and the list follows thread order and then script order.
Distinct sites remain distinct when their targets coincide. `JoinLinear` is
exactly the additional requirement that the target list has no repetition.
This is source provenance for the script model, with no native owner claim.
-/

namespace Minerva.Process.Deadlock.Join

variable {L Θ : Type*}

/-- The thread, script position, and target of one join occurrence. -/
structure Site (Θ : Type*) where
  thread : Θ
  position : ℕ
  target : Θ
  deriving DecidableEq

/-- Enumerate joins while counting every operation from the supplied position. -/
def sitesFrom (thread : Θ) (start : ℕ) : List (Op L Θ) → List (Site Θ)
  | [] => []
  | .acquire _ :: rest | .release _ :: rest => sitesFrom thread (start + 1) rest
  | .join target :: rest => ⟨thread, start, target⟩ :: sitesFrom thread (start + 1) rest

/-- Enumerate the finite thread family in its canonical index order. -/
def sites {m : ℕ} (P : Fin m → List (Op L (Fin m))) : List (Site (Fin m)) :=
  (List.finRange m).flatMap fun thread => sitesFrom thread 0 (P thread)

/-- Membership records the exact prefix preceding the join. -/
theorem sitesFrom_mem_iff (thread : Θ) (start : ℕ) (ops : List (Op L Θ))
    (site : Site Θ) :
    site ∈ sitesFrom thread start ops ↔
      site.thread = thread ∧ ∃ before suffix,
        ops = before ++ .join site.target :: suffix ∧
          site.position = start + before.length := by
  induction ops generalizing start with
  | nil => simp [sitesFrom]
  | cons op rest ih =>
      cases op with
      | acquire lock =>
          rw [sitesFrom, ih]
          constructor
          · rintro ⟨hthread, before, suffix, hrest, hposition⟩
            refine ⟨hthread, .acquire lock :: before, suffix, ?_, ?_⟩
            · simp [hrest]
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition
          · rintro ⟨hthread, before, suffix, hops, hposition⟩
            cases before with
            | nil => simp at hops
            | cons head before =>
                obtain ⟨rfl, hrest⟩ := List.cons.inj hops
                refine ⟨hthread, before, suffix, hrest, ?_⟩
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition
      | release lock =>
          rw [sitesFrom, ih]
          constructor
          · rintro ⟨hthread, before, suffix, hrest, hposition⟩
            refine ⟨hthread, .release lock :: before, suffix, ?_, ?_⟩
            · simp [hrest]
            · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition
          · rintro ⟨hthread, before, suffix, hops, hposition⟩
            cases before with
            | nil => simp at hops
            | cons head before =>
                obtain ⟨rfl, hrest⟩ := List.cons.inj hops
                refine ⟨hthread, before, suffix, hrest, ?_⟩
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition
      | join target =>
          rw [sitesFrom, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hthread, before, suffix, hrest, hposition⟩)
            · exact ⟨rfl, [], rest, rfl, by simp⟩
            · refine ⟨hthread, .join target :: before, suffix, ?_, ?_⟩
              · simp [hrest]
              · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition
          · rintro ⟨hthread, before, suffix, hops, hposition⟩
            cases before with
            | nil =>
                left
                obtain ⟨htarget, _⟩ := List.cons.inj hops
                cases site
                simp_all
            | cons head before =>
                right
                obtain ⟨rfl, hrest⟩ := List.cons.inj hops
                refine ⟨hthread, before, suffix, hrest, ?_⟩
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hposition

/-- A family site identifies an actual join and its complete preceding prefix. -/
theorem sites_mem_iff {m : ℕ} (P : Fin m → List (Op L (Fin m)))
    (site : Site (Fin m)) :
    site ∈ sites P ↔ ∃ before suffix,
      P site.thread = before ++ .join site.target :: suffix ∧
        site.position = before.length := by
  simp only [sites, List.mem_flatMap]
  constructor
  · rintro ⟨thread, _, hsite⟩
    obtain ⟨hthread, before, suffix, hops, hposition⟩ :=
      (sitesFrom_mem_iff thread 0 (P thread) site).mp hsite
    exact ⟨before, suffix, hthread ▸ hops, by simpa using hposition⟩
  · rintro ⟨before, suffix, hops, hposition⟩
    exact ⟨site.thread, List.mem_finRange site.thread,
      (sitesFrom_mem_iff site.thread 0 (P site.thread) site).mpr
        ⟨rfl, before, suffix, hops, by simpa using hposition⟩⟩

/-- The recorded position reads the actual join without a default lookup. -/
theorem sites_getElem?_iff {m : ℕ} (P : Fin m → List (Op L (Fin m)))
    (site : Site (Fin m)) :
    site ∈ sites P ↔ (P site.thread)[site.position]? = some (.join site.target) := by
  rw [sites_mem_iff]
  constructor
  · rintro ⟨before, suffix, hops, hposition⟩
    rw [hops, hposition, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · intro hsite
    obtain ⟨hbound, hop⟩ := List.getElem?_eq_some_iff.mp hsite
    refine ⟨(P site.thread).take site.position,
      (P site.thread).drop (site.position + 1), ?_, ?_⟩
    · rw [← hop, ← List.drop_eq_getElem_cons hbound]
      exact (List.take_append_drop site.position (P site.thread)).symm
    · simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hbound)]

private theorem sitesFrom_nodup (thread : Θ) (start : ℕ) (ops : List (Op L Θ)) :
    (sitesFrom thread start ops).Nodup := by
  induction ops generalizing start with
  | nil => simp [sitesFrom]
  | cons op rest ih =>
      cases op with
      | acquire lock => exact ih (start + 1)
      | release lock => exact ih (start + 1)
      | join target =>
          rw [sitesFrom, List.nodup_cons]
          refine ⟨?_, ih (start + 1)⟩
          intro hsite
          obtain ⟨_, before, suffix, _, hposition⟩ :=
            (sitesFrom_mem_iff thread (start + 1) rest ⟨thread, start, target⟩).mp hsite
          simp only at hposition
          omega

/-- Occurrence identities are unique independently of their targets. -/
theorem sites_nodup {m : ℕ} (P : Fin m → List (Op L (Fin m))) :
    (sites P).Nodup := by
  rw [sites, List.nodup_flatMap]
  refine ⟨fun thread _ => sitesFrom_nodup thread 0 (P thread),
    (List.nodup_finRange m).imp ?_⟩
  intro thread other hne site hleft hright
  have hthread := ((sitesFrom_mem_iff thread 0 (P thread) site).mp hleft).1
  have hother := ((sitesFrom_mem_iff other 0 (P other) site).mp hright).1
  exact hne (hthread.symm.trans hother)

private theorem sitesFrom_targets (thread : Θ) (start : ℕ) (ops : List (Op L Θ)) :
    (sitesFrom thread start ops).map Site.target = join_targets ops := by
  induction ops generalizing start with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [sitesFrom, join_targets, ih]

private theorem sites_targets {m : ℕ} (P : Fin m → List (Op L (Fin m))) :
    (sites P).map Site.target =
      (List.finRange m).flatMap fun thread => join_targets (P thread) := by
  simp [sites, List.map_flatMap, sitesFrom_targets]

/-- Completion linearity is exactly the absence of repeated site targets. -/
theorem sites_targets_nodup_iff {m : ℕ} (P : Fin m → List (Op L (Fin m))) :
    ((sites P).map Site.target).Nodup ↔ JoinLinear P := by
  rw [sites_targets, List.nodup_flatMap]
  constructor
  · rintro ⟨hlocal, hseparate⟩
    refine ⟨fun thread => hlocal thread (List.mem_finRange thread), ?_⟩
    haveI : Std.Symm (fun thread other =>
        (join_targets (P thread)).Disjoint (join_targets (P other))) :=
      ⟨fun _ _ h => List.disjoint_comm.mp h⟩
    exact fun thread other hne => hseparate.forall
      (List.mem_finRange thread) (List.mem_finRange other) hne
  · rintro ⟨hlocal, hseparate⟩
    exact ⟨fun thread _ => hlocal thread,
      (List.nodup_finRange m).pairwise_of_forall_ne
        (fun thread _ other _ hne => hseparate thread other hne)⟩

/-- In a linear family, equal targets determine the complete site. -/
theorem sites_target_unique {m : ℕ} {P : Fin m → List (Op L (Fin m))}
    (linear : JoinLinear P) {left right : Site (Fin m)}
    (hleft : left ∈ sites P) (hright : right ∈ sites P)
    (htarget : left.target = right.target) : left = right := by
  exact List.inj_on_of_nodup_map ((sites_targets_nodup_iff P).mpr linear)
    hleft hright htarget

/-- Bounded profile indices have distinct targets in a linear family. -/
theorem sites_target_injective {m : ℕ} {P : Fin m → List (Op L (Fin m))}
    (linear : JoinLinear P) :
    Function.Injective (fun index : Fin (sites P).length =>
      ((sites P)[index.val]).target) := by
  intro left right htarget
  apply (sites_nodup P).injective_get
  exact sites_target_unique linear (List.getElem_mem left.isLt)
    (List.getElem_mem right.isLt) htarget

end Minerva.Process.Deadlock.Join

/-- info: 'Minerva.Process.Deadlock.Join.instDecidableEqSite' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.instDecidableEqSite

/-- info: 'Minerva.Process.Deadlock.Join.sitesFrom_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sitesFrom_mem_iff

/-- info: 'Minerva.Process.Deadlock.Join.sites_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_mem_iff

/-- info: 'Minerva.Process.Deadlock.Join.sites_getElem?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_getElem?_iff

/-- info: 'Minerva.Process.Deadlock.Join.sites_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_nodup

/-- info: 'Minerva.Process.Deadlock.Join.sites_targets_nodup_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_targets_nodup_iff

/-- info: 'Minerva.Process.Deadlock.Join.sites_target_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_target_unique

/-- info: 'Minerva.Process.Deadlock.Join.sites_target_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.sites_target_injective

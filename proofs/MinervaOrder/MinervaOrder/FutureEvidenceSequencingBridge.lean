import MinervaOrder.FutureEvidenceAggregate
import MinervaOrder.FutureEvidenceTransparentCore
import MinervaOrder.FutureEvidenceBranchSpan

/-!
# Bridges between search, handling, cuts, the core, and the aggregate

The three operations of the positive sequencing layer cooperate, and this module
states how.

* Search, then resolve. Handling the greatest safe lifting of a program is nested
  handling: resolve every fiber, then resolve the program. Among the programs
  whose projection is below `k`, the lifting has the greatest resolved value.
  The resolved search at an input is the least future upper bound of its fibers:
  it is below `y` exactly when every witness over every transported input is
  below the transport of `y`. A later witness therefore bounds the current value
  from below. The current value can still be the bottom: a handler may send
  every witness to the bottom.
* Resolve, then cut. The cut of a handled program is the handled masked profile.
  A handler therefore reads the obligation of a program along any cosieve of
  futures without running the program again.
* Resolve into safe evidence. A handler whose value map lands in a full
  subalgebra factors through it. With the hereditary core this is the certificate
  that a handled program is history-transparent.
* Aggregate a free family. The aggregate of a free family is transparent for a
  history diagram exactly when every fiber of the family is empty at every world
  with two distinct histories. A returned witness always separates two current
  histories, in the aggregate as in the family.

Boundary: the base category has world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A D E : C ⥤ Type u}

namespace Enumeration

open Program

variable {p : E ⟶ A} (enum : Enumeration p) (Q : Algebra C) (g : E ⟶ Q.A)

/-- Search, then resolve: handling the lifting is nested handling. -/
theorem handle_lift (k : Program D A) :
    handle Q g (enum.lift k) = handle Q (handle Q g enum.search) k :=
  handle_star Q g k enum.search

/-- Among the programs whose projection is below `k`, the lifting has the greatest resolved
value. -/
theorem handle_le_handle_lift {l : Program D E} {k : Program D A} (safe : Le (l ⋆ pure p) k)
    (c : C) (x : D.obj c) :
    AlgebraOrder.Le Q ((handle Q g l).app c x) ((handle Q g (enum.lift k)).app c x) :=
  handle_mono Q g ((enum.map_le_iff_le_lift l k).mp safe) c x

/-- The resolved search is the least future upper bound of the fibers. -/
theorem handle_search_le_iff {c : C} (a : A.obj c) (y : Q.A.obj c) :
    AlgebraOrder.Le Q ((handle Q g enum.search).app c a) y ↔
      ∀ (d : C) (f : c ⟶ d) (e : E.obj d), p.app d e = A.map f a →
        AlgebraOrder.Le Q (g.app d e) (Q.A.map f y) := by
  change AlgebraOrder.Le Q (Q.a.app c ((enum.search.app c a).map g)) y ↔ _
  rw [AlgebraOrder.action_le_iff]
  constructor
  · intro bound d f e over
    exact bound d f _ ((Behavior.mem_map g _ f _).mpr ⟨e, (enum.mem_search a f e).mpr over, rfl⟩)
  · intro bound d f q member
    obtain ⟨e, he, rfl⟩ := (Behavior.mem_map g _ f q).mp member
    exact bound d f e ((enum.mem_search a f e).mp he)

end Enumeration

namespace Program

variable (Q : Algebra C) (g : E ⟶ Q.A)

/-- Resolve, then cut: the cut of a handled program is the handled masked profile. -/
theorem cut_handle (r : Program D E) {c : C} (S : Cosieve c) (x : D.obj c) :
    cut Q S ((handle Q g r).app c x) = Q.a.app c (((r.app c x).mask S).map g) := by
  change cut Q S (Q.a.app c ((r.app c x).map g)) = _
  rw [Cut.action, Behavior.map_mask]

/-- A handler whose value map lands in a full subalgebra factors through it. -/
theorem handle_sub (U : Algebra.Sub Q) (g' : E ⟶ U.carrier) (r : Program D E) :
    handle U.algebra g' r ≫ U.inclusion = handle Q (g' ≫ U.inclusion) r :=
  handle_hom U.incl g' r

/-- A program handled through the hereditary core is fixed by every merging cut: the handled
value is history-transparent evidence. -/
theorem mergeCut_handle_core (H : C ⥤ Type u) (g' : E ⟶ (core Q H).carrier) (r : Program D E)
    {c : C} (h h' : H.obj c) (x : D.obj c) :
    mergeCut Q H h h' ((handle Q (g' ≫ (core Q H).inclusion) r).app c x) =
      (handle Q (g' ≫ (core Q H).inclusion) r).app c x := by
  rw [← handle_sub]
  have fixed := ((handle (core Q H).algebra g' r).app c x).2 c (𝟙 c) h h'
  rwa [Q.A.map_id_apply] at fixed

end Program

/-- The aggregate of a free family is transparent exactly when the total diagram is empty at
every world with two distinct histories. -/
theorem aggregate_free_transparent_iff (B : A.Elements ⥤ Type u) (H : C ⥤ Type u) :
    Transparent (Aggregate.free B).algebra H ↔
      ∀ (c : C) (h h' : H.obj c), h ≠ h' → IsEmpty ((totalFunctor B).obj c) :=
  free_transparent_iff (totalFunctor B) H

/-- The total diagram is empty at a world exactly when every fiber there is empty. -/
theorem total_isEmpty_iff (B : A.Elements ⥤ Type u) (c : C) :
    IsEmpty ((totalFunctor B).obj c) ↔ ∀ a : A.obj c, IsEmpty (B.obj ⟨c, a⟩) := by
  constructor
  · intro empty a
    exact ⟨fun b => empty.elim ⟨a, b⟩⟩
  · intro empty
    exact ⟨fun w => (empty w.1).elim w.2⟩

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.handle_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.handle_lift

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.handle_le_handle_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.handle_le_handle_lift

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.handle_search_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.handle_search_le_iff

/-- info: 'MinervaOrder.FutureEvidence.Program.cut_handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.cut_handle

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_sub

/-- info: 'MinervaOrder.FutureEvidence.Program.mergeCut_handle_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mergeCut_handle_core

/-- info: 'MinervaOrder.FutureEvidence.aggregate_free_transparent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.aggregate_free_transparent_iff

/-- info: 'MinervaOrder.FutureEvidence.total_isEmpty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.total_isEmpty_iff

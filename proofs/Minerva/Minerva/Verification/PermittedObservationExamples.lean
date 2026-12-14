import Minerva.Verification.PermittedObservationMonitor
import Minerva.Verification.PermittedObservationHard

/-! Worst-case compilation, refusal regressions and a counterexample
to evaluating the recurrence on permitted children alone. -/

namespace Minerva.Verification.DotMapRekey.Display.Permission

namespace Table

variable {D : Type} [DecidableEq D] {ds : List D}

/-- One protected pair per dot. No diagonal entries or reverse pairs. -/
def difficult (ds : List D) : Pairs D :=
  ds.map fun d =>
    ((fun e => if e = d then .unseen else live), fun e => if e = d then .removed else live)

private theorem difficult_iff (cover : ∀ d, d ∈ ds) (q : State D) :
    Harmless (protectedBy (difficult ds)) q ↔ ¬ Lone q := by
  constructor
  · rintro ok ⟨d, rfl⟩
    have pair := ok (fun e => if e = d then .unseen else live)
      (fun e => if e = d then .removed else live) (List.mem_map.mpr ⟨d, cover d, rfl⟩)
    simp [shows_isolate, Cell.merge, live] at pair
  · intro safe a b mem
    obtain ⟨d, _, eq⟩ := List.mem_map.mp mem
    apply (hard_iff q).mpr safe a b
    cases Prod.mk.inj eq with
    | intro ha hb =>
      rw [← ha, ← hb]
      exact Or.inr ⟨d, by simp [live], by simp [live], fun e ne => by simp [ne]⟩

/-- The executable compiler attains the universal maximum with only n
pairs. Every deterministic monitor of this language needs this many states. -/
theorem worst [Fintype D] (cover : ∀ d, d ∈ ds) :
    size ds cover (difficult ds) = 3 ^ Fintype.card D - Fintype.card D ∧
    ∀ (S : Type) [Finite S] (M : Machine D S), M.Exact (protectedBy (difficult ds)) →
      3 ^ Fintype.card D - Fintype.card D ≤ Nat.card S := by
  have lower (S : Type) [Finite S] (M : Machine D S) (ok : M.Exact (protectedBy (difficult ds))) :
      3 ^ Fintype.card D - Fintype.card D ≤ Nat.card S := by
    have eq (ms : List (State D)) (q : State D) :
        Accepted (protectedBy (difficult ds)) q ms ↔ Accepted (Hard D) q ms := by
      induction ms generalizing q with
      | nil => rfl
      | cons m ms ih => rw [Accepted, Accepted, difficult_iff cover, hard_iff, ih]
    rw [← hard_size]
    exact M.lower fun ms => (ok ms).trans (eq ms empty)
  refine ⟨?_, lower⟩
  let C := compile ds cover (difficult ds)
  rw [size_exact]
  exact le_antisymm (classes_bound _) (by rw [← C.state_count]; exact lower _ _ C.exact_machine)

end Table

namespace Examples

private def domain : List Bool := [false, true]
private theorem complete : ∀ d, d ∈ domain := by rintro (_ | _) <;> simp [domain]

#guard Table.size ([] : List Empty) (fun d => nomatch d) [] == 1
#guard Table.size [()] (fun _ => by simp) (Table.difficult [()]) == 2
#guard Table.size domain complete [] == 1
#guard Table.size domain complete (Table.difficult domain) == 7
#guard Table.size [false, true, false] (by rintro (_ | _) <;> simp) (Table.difficult domain) == 7
#guard Table.size (List.finRange 3) (by simp) (Table.difficult (List.finRange 3)) == 24

private def permits (pairs : Pairs Bool) (ms : List (State Bool)) : Bool :=
  let m := (Table.compile domain complete pairs).machine
  (m.run m.initial ms).isSome

-- The offer and removal are safe separately. Both orders reveal the hidden bit.
private def pair := Table.difficult [true]
#guard permits pair [raise false true]
#guard permits pair [raise true false]
#guard !permits pair [raise true false, raise false true]
#guard !permits pair [raise false true, raise true false]

-- The initial cut can be unsafe. A joint delivery may still be safe.
private def exposed : Pairs Bool := [(empty, fun _ => live)]
#guard permits exposed []
#guard !permits exposed [empty]
#guard permits exposed [fun _ => .removed]
#guard permits exposed [raise false false, empty]

-- The first dot may already be live. Offering the second hides it.
private def guarded : Pairs Bool := [(empty, raise false false)]
#guard !permits guarded [raise true false, raise true true]
#guard permits guarded [raise true false, raise false false, raise true true]

/-- Dropping denied children from `inert_iff` would authorize a leak.
Every allowed strict child already absorbs x. The forbidden child
removing the guard becomes allowed if we fold x into the current cut. -/
theorem pruning_unsound :
    ∃ (pairs : Pairs Bool) (q x : State Bool),
      Harmless (protectedBy pairs) q ∧ Harmless (protectedBy pairs) (merge q x) ∧
      (∀ d b, merge q (raise d b) ≠ q → Harmless (protectedBy pairs) (merge q (raise d b)) →
        Inert (protectedBy pairs) (merge q (raise d b)) x) ∧
      ¬ Inert (protectedBy pairs) q x := by
  let q : State Bool := raise true false
  let x : State Bool := raise false false
  have check (s : State Bool) :
      Harmless (protectedBy guarded) s ↔ (Shows empty s ↔ Shows x s) := by
    constructor
    · exact fun h => h _ _ List.mem_cons_self
    · intro h a b mem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact h
  have denied : ¬ Harmless (protectedBy guarded) (merge q (raise true true)) := by
    simp [check, Shows, Present, merge, empty, x, q, raise, Cell.merge, live]
  refine ⟨guarded, q, x, ?_, ?_, ?_, ?_⟩
  · exact (check _).mpr (iff_of_true ⟨true, rfl⟩ ⟨true, rfl⟩)
  · exact (check _).mpr (iff_of_true ⟨true, rfl⟩ ⟨true, rfl⟩)
  · rintro (_ | _) b strict ok
    · have absorbs : merge (merge q (raise false b)) x = merge q (raise false b) := by
        funext d
        cases b <;> cases d <;> rfl
      unfold Inert
      rw [absorbs]
      exact fun _ => Iff.rfl
    · cases b
      · exact (strict (by funext d; cases d <;> rfl)).elim
      · exact (denied ok).elim
  · intro inert
    apply denied
    apply (inert (raise true true)).mpr
    exact (check _).mpr (iff_of_true ⟨false, rfl⟩ ⟨false, rfl⟩)

end Examples

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Table.worst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Table.worst

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Examples.pruning_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Examples.pruning_unsound

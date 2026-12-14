import Minerva.Process.Scoped.Substitution
import Minerva.Process.Scoped.Offers

namespace Minerva.Process.Scoped

private theorem Closure.Corresponds.offer {left right : Closure}
    (related : Corresponds left right) : left.offer = right.offer := by
  cases related <;> simp_all [Closure.offer]

theorem State.Corresponds.offers {left right : State} (related : Corresponds left right) :
    left.offers = right.offers := by
  have mapped : left.active.map Closure.offer = right.active.map Closure.offer := by
    have active := related.1
    generalize left.active = xs, right.active = ys at active ⊢
    induction active with
    | zero => rfl
    | cons head _ ih => simp only [Multiset.map_cons, head.offer, ih]
  exact congrArg Multiset.toFinset mapped

/-- Representation changes preserve completion as well as the existence of a step. -/
theorem State.Corresponds.readiness {left right : State} (related : Corresponds left right) :
    left.readiness = right.readiness := by
  unfold State.readiness State.enabled
  rw [related.offers]

end Minerva.Process.Scoped

/--
info: 'Minerva.Process.Scoped.State.Corresponds.offers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.Corresponds.offers
/--
info: 'Minerva.Process.Scoped.State.Corresponds.readiness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.Corresponds.readiness

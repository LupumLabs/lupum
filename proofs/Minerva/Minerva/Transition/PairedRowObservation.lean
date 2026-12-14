import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Preserving endings and worst spend at a typed boundary

Continuing rows match the reply, a related successor and an upper bound
for the actual charge. At source terminals, possible reasons and the
largest charge can be checked independently. This suffices for ending
support and all-run budget checks.
-/

namespace Minerva.Transition.PairedRowObservation

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend

universe i u
variable {I : Interface.{i}} {v : I.View} {d : Nat} {p : Pricing I}

abbrev StateRelation (I : Interface.{i}) :=
  {v : I.View} → I.State v → I.State v → Prop

/-- Directed matching for ending support and worst spend. A terminal used
to match spend may have a different reason. -/
structure Match (p : Pricing I) (R : StateRelation I) : Prop where
  continuing : ∀ {v} {s t : I.State v} {a : I.Command v} {r : I.Response a}
    {s' : I.State (I.next r)} {k}, R s t → p.priced s a (.inl ⟨r, s'⟩) k →
      ∃ t' l, p.priced t a (.inl ⟨r, t'⟩) l ∧ R s' t' ∧ k ≤ l
  terminalReason : ∀ {v} {s t : I.State v} {a : I.Command v} {reason k},
    R s t → p.priced s a (.inr reason) k → ∃ l, p.priced t a (.inr reason) l
  terminalSpend : ∀ {v} {s t : I.State v} {a : I.Command v} {reason k},
    R s t → p.priced s a (.inr reason) k → ∃ nextReason l,
      p.priced t a (.inr nextReason) l ∧ k ≤ l

variable {R : StateRelation I}

theorem Match.ends (matchRows : Match p R) (c : Client I d v) (e : Ending I.Terminal) :
    ∀ {s t : I.State v}, R s t → c.Ends s e → c.Ends t e := by
  induction c with
  | halt _ => exact fun _ ending => ending
  | act a branch ih =>
    intro s t related
    rintro (⟨reason, row, rfl⟩ | ⟨r, s', row, tail⟩)
    · obtain ⟨_, paid⟩ := (p.project ..).1 row
      obtain ⟨l, paid'⟩ := matchRows.terminalReason related paid
      exact Or.inl ⟨reason, (p.project ..).2 ⟨l, paid'⟩, rfl⟩
    · obtain ⟨_, paid⟩ := (p.project ..).1 row
      obtain ⟨t', l, paid', next, _⟩ := matchRows.continuing related paid
      exact Or.inr ⟨r, t', (p.project ..).2 ⟨l, paid'⟩, ih r next tail⟩

theorem Match.spend (matchRows : Match p R) (c : Client I d v) (e : Ending I.Terminal)
    (k : Nat) : ∀ {s t : I.State v}, R s t → Runs p c s e k →
      ∃ e' l, Runs p c t e' l ∧ k ≤ l := by
  induction c generalizing k with
  | halt pass =>
    intro s t related run
    exact ⟨e, k, run, Nat.le_refl _⟩
  | act a branch ih =>
    intro s t related
    rintro (⟨reason, row, rfl⟩ | ⟨r, s', inc, rest, row, tail, rfl⟩)
    · obtain ⟨nextReason, l, row', le⟩ := matchRows.terminalSpend related row
      exact ⟨.source nextReason, l, Or.inl ⟨nextReason, row', rfl⟩, le⟩
    · obtain ⟨t', inc', row', next, leInc⟩ := matchRows.continuing related row
      obtain ⟨e', rest', tail', leRest⟩ := ih r rest next tail
      exact ⟨e', inc' + rest', Or.inr ⟨r, t', inc', rest', row', tail', rfl⟩,
        Nat.add_le_add leInc leRest⟩

/-- The two observations transfer in both directions along a symmetric match. -/
theorem Match.observations (matchRows : Match p R)
    (symm : ∀ {w : I.View} {x y : I.State w}, R x y → R y x)
    (c : Client I d v) {s t : I.State v} (related : R s t) :
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
      (∀ b, Safe p c (initial (· = s)) b ↔ Safe p c (initial (· = t)) b) := by
  refine ⟨fun e => ⟨matchRows.ends c e related, matchRows.ends c e (symm related)⟩, ?_⟩
  intro b
  rw [safe_initial_iff, safe_initial_iff]
  constructor
  · rintro safe _ rfl e k run
    obtain ⟨e', l, matched, le⟩ := matchRows.spend c e k (symm related) run
    exact le.trans (safe _ rfl e' l matched)
  · rintro safe _ rfl e k run
    obtain ⟨e', l, matched, le⟩ := matchRows.spend c e k related run
    exact le.trans (safe _ rfl e' l matched)

/-- At a class projection, compare reply-weighted successor classes and
terminal reason support. The terminal maximum ranges over every reason. -/
theorem match_of_classMaxima (Class : I.View → Type u) (key : ∀ w, I.State w → Class w)
    (fees : ∀ {w} (a : I.Command w) (r : I.Response a), Class w → Class (I.next r) → Option Nat)
    (cont : ∀ {w} (a : I.Command w) (r : I.Response a),
      ClassFeeMaxima p a r (key w) (key (I.next r)) (fees a r))
    (reasons : ∀ {w} (s t : I.State w) (a : I.Command w), key w s = key w t →
      ∀ reason, (∃ k, p.priced s a (.inr reason) k) ↔ ∃ k, p.priced t a (.inr reason) k)
    (terminalPeak : ∀ {w}, I.Command w → Class w → Option Nat)
    (term : ∀ {w} (s : I.State w) (a : I.Command w),
      FiberMaxima (fun (_ : Unit) k => ∃ reason, p.priced s a (.inr reason) k)
        (fun _ => terminalPeak a (key w s))) :
    Match p (fun {w} s t => key w s = key w t) := by
  constructor
  · intro w s t a r s' k same row
    obtain ⟨l, hit, le⟩ := (cont a r s).2 _ k ⟨s', rfl, row⟩
    obtain ⟨t', target, row'⟩ := (cont a r t).1 _ l (by simpa only [same] using hit)
    exact ⟨t', l, row', target.symm, le⟩
  · intro w s t a reason k same row
    exact (reasons s t a same reason).1 ⟨k, row⟩
  · intro w s t a reason k same row
    obtain ⟨l, hit, le⟩ := (term s a).2 () k ⟨reason, row⟩
    obtain ⟨nextReason, row'⟩ := (term t a).1 () l (by simpa only [same] using hit)
    exact ⟨nextReason, l, row', le⟩

end Minerva.Transition.PairedRowObservation

/-- info: 'Minerva.Transition.PairedRowObservation.Match.ends' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservation.Match.ends

/-- info: 'Minerva.Transition.PairedRowObservation.Match.spend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservation.Match.spend

/-- info: 'Minerva.Transition.PairedRowObservation.Match.observations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservation.Match.observations

/-- info: 'Minerva.Transition.PairedRowObservation.match_of_classMaxima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservation.match_of_classMaxima

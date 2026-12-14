import Minerva.Transition.PairedRowObservation

set_option autoImplicit false

/-! # Immediate maxima for priced row observations

A terminal row can match spend with any immediate row. Total clients and
nonnegative fees ensure a continuing witness pays at least that row's fee.
Terminal reasons still need their own exact support witnesses.
-/

namespace Minerva.Transition.PairedRowImmediateObservation

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend
open Minerva.Transition.PairedRowObservation (StateRelation)

universe i u
variable {I : Interface.{i}} {v : I.View} {d : Nat} {p : Pricing I}

structure Match (p : Pricing I) (R : StateRelation I) : Prop where
  continuing : ∀ {v} {s t : I.State v} {a : I.Command v} {r : I.Response a}
    {s' : I.State (I.next r)} {k}, R s t → p.priced s a (.inl ⟨r, s'⟩) k →
      ∃ t' l, p.priced t a (.inl ⟨r, t'⟩) l ∧ R s' t' ∧ k ≤ l
  terminalReason : ∀ {v} {s t : I.State v} {a : I.Command v} {reason k},
    R s t → p.priced s a (.inr reason) k → ∃ l, p.priced t a (.inr reason) l
  terminalSpend : ∀ {v} {s t : I.State v} {a : I.Command v} {reason k},
    R s t → p.priced s a (.inr reason) k → ∃ o l, p.priced t a o l ∧ k ≤ l

variable {R : StateRelation I}

private theorem Match.unpriced (m : Match p R) :
    PairedRowObservation.Match (uniform (fun _ => 0)) R where
  continuing := by
    intro _ s t a r s' k related row
    obtain ⟨_, paid⟩ := (p.project s a _).1 row.1
    obtain ⟨t', l, hit, next, _⟩ := m.continuing related paid
    exact ⟨t', 0, ⟨(p.project t a _).2 ⟨l, hit⟩, rfl⟩, next, Nat.le_of_eq row.2⟩
  terminalReason := by
    intro _ s t a reason _ related row
    obtain ⟨_, paid⟩ := (p.project s a _).1 row.1
    obtain ⟨l, hit⟩ := m.terminalReason related paid
    exact ⟨0, (p.project t a _).2 ⟨l, hit⟩, rfl⟩
  terminalSpend := by
    intro _ s t a reason k related row
    obtain ⟨_, paid⟩ := (p.project s a _).1 row.1
    obtain ⟨l, hit⟩ := m.terminalReason related paid
    exact ⟨reason, 0, ⟨(p.project t a _).2 ⟨l, hit⟩, rfl⟩, Nat.le_of_eq row.2⟩

theorem Match.ends (m : Match p R) (c : Client I d v) (e : Ending I.Terminal)
    {s t : I.State v} (related : R s t) : c.Ends s e → c.Ends t e :=
  m.unpriced.ends c e related

private theorem completes (p : Pricing I) (c : Client I d v) (s : I.State v) :
    ∃ e k, Runs p c s e k := by
  obtain ⟨e, ending⟩ := c.exists_ending s
  exact ⟨e, (ends_iff_exists_runs p c s e).1 ending⟩

theorem Match.spend (m : Match p R) (c : Client I d v) (e : Ending I.Terminal)
    (k : Nat) : ∀ {s t : I.State v}, R s t → Runs p c s e k →
      ∃ e' l, Runs p c t e' l ∧ k ≤ l := by
  induction c generalizing k with
  | halt pass =>
    intro s t related run
    exact ⟨e, k, run, Nat.le_refl _⟩
  | act a branch ih =>
    intro s t related
    rintro (⟨reason, row, rfl⟩ | ⟨r, s', inc, rest, row, tail, rfl⟩)
    · obtain ⟨outcome, l, row', le⟩ := m.terminalSpend related row
      cases outcome with
      | inl target =>
        obtain ⟨r, t'⟩ := target
        obtain ⟨e', tail, finish⟩ := completes p (branch r) t'
        exact ⟨e', l + tail, Or.inr ⟨r, t', l, tail, row', finish, rfl⟩,
          le.trans (Nat.le_add_right l tail)⟩
      | inr ending =>
        exact ⟨.source ending, l, Or.inl ⟨ending, row', rfl⟩, le⟩
    · obtain ⟨t', inc', row', next, leInc⟩ := m.continuing related row
      obtain ⟨e', rest', tail', leRest⟩ := ih r rest next tail
      exact ⟨e', inc' + rest', Or.inr ⟨r, t', inc', rest', row', tail', rfl⟩,
        Nat.add_le_add leInc leRest⟩

theorem Match.observations (m : Match p R)
    (symm : ∀ {w : I.View} {x y : I.State w}, R x y → R y x)
    (c : Client I d v) {s t : I.State v} (related : R s t) :
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
      (∀ b, Safe p c (initial (· = s)) b ↔ Safe p c (initial (· = t)) b) := by
  refine ⟨fun e => ⟨m.ends c e related, m.ends c e (symm related)⟩, fun b => ?_⟩
  rw [safe_initial_iff, safe_initial_iff]
  constructor
  · rintro safe _ rfl e k run
    obtain ⟨e', l, matched, le⟩ := m.spend c e k (symm related) run
    exact le.trans (safe _ rfl e' l matched)
  · rintro safe _ rfl e k run
    obtain ⟨e', l, matched, le⟩ := m.spend c e k related run
    exact le.trans (safe _ rfl e' l matched)

/-- A shared immediate maximum replaces the shared terminal maximum. Each
class fee is attained from every concrete representative of that class. -/
theorem match_of_classMaxima (Class : I.View → Type u) (key : ∀ w, I.State w → Class w)
    (fees : ∀ {w} (a : I.Command w) (r : I.Response a), Class w → Class (I.next r) → Option Nat)
    (cont : ∀ {w} (a : I.Command w) (r : I.Response a),
      ClassFeeMaxima p a r (key w) (key (I.next r)) (fees a r))
    (reasons : ∀ {w} (s t : I.State w) (a : I.Command w), key w s = key w t →
      ∀ reason, (∃ k, p.priced s a (.inr reason) k) ↔ ∃ k, p.priced t a (.inr reason) k)
    (immediatePeak : ∀ {w}, I.Command w → Class w → Nat)
    (immediate : ∀ {w} (s : I.State w) (a : I.Command w),
      FiberMaxima (fun (_ : Unit) k => ∃ outcome, p.priced s a outcome k)
        (fun _ => some (immediatePeak a (key w s)))) :
    Match p (fun {w} s t => key w s = key w t) := by
  constructor
  · intro w s t a r s' k same row
    obtain ⟨l, hit, le⟩ := (cont a r s).2 _ k ⟨s', rfl, row⟩
    obtain ⟨t', target, row'⟩ := (cont a r t).1 _ l (by simpa only [same] using hit)
    exact ⟨t', l, row', target.symm, le⟩
  · intro w s t a reason k same row
    exact (reasons s t a same reason).1 ⟨k, row⟩
  · intro w s t a reason k same row
    obtain ⟨l, hit, le⟩ := (immediate s a).2 () k ⟨.inr reason, row⟩
    obtain ⟨witness, paid⟩ := (immediate t a).1 () l (by simpa only [same] using hit)
    exact ⟨witness, l, paid, le⟩

end Minerva.Transition.PairedRowImmediateObservation

/-- info: 'Minerva.Transition.PairedRowImmediateObservation.Match.ends' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservation.Match.ends

/-- info: 'Minerva.Transition.PairedRowImmediateObservation.Match.spend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservation.Match.spend

/-- info: 'Minerva.Transition.PairedRowImmediateObservation.Match.observations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservation.Match.observations

/-- info: 'Minerva.Transition.PairedRowImmediateObservation.match_of_classMaxima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowImmediateObservation.match_of_classMaxima

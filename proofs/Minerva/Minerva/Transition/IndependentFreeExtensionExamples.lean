import Minerva.Transition.IndependentFreeExtension

set_option autoImplicit false

/-!
# Independent free extension controls

Both old roots have a private bit that no old client can observe. The first
linked model has a free frame that chooses either writeback under one public
reply. A later free call reads the writeback and may end the source. The second
model keeps the menu and old priced rows, but makes the frame command's free
source ending depend on the old bit.
-/

namespace Minerva.Transition.IndependentFreeExtensionExamples

open TypedExitTesting PairedRowSpend IndependentFreeExtension

private abbrev Outcome := (Σ _ : Unit, Bool) ⊕ Bool

private def oldRow (s : Bool) : Outcome → Prop
  | .inl ⟨_, t⟩ => t = s
  | .inr reason => reason = true

private def oldInterface : Interface where
  View := Bool
  State _ := Bool
  Command _ := Unit
  Response _ := Unit
  next _ := true
  Terminal := Bool
  row s _ o := oldRow s o
  total := fun s _ => ⟨.inl ⟨(), s⟩, rfl⟩

private def oldPricing : Pricing oldInterface := uniform (fun {_} _ => 4)

private theorem old_runs_iff {d : Nat} {v : oldInterface.View} (c : Client oldInterface d v)
    (s t : oldInterface.State v) (e : Ending oldInterface.Terminal) (k : Nat) :
    Runs oldPricing c s e k ↔ Runs oldPricing c t e k := by
  induction c generalizing k with
  | halt pass => rfl
  | act a b ih =>
      constructor
      · rintro (⟨reason, row, rfl⟩ | ⟨r, x, fee, rest, ⟨eq, paid⟩, tail, rfl⟩)
        · exact Or.inl ⟨reason, row, rfl⟩
        · have same : x = s := eq
          subst x
          exact Or.inr ⟨r, t, fee, rest, ⟨rfl, paid⟩, (ih r s t rest).1 tail, rfl⟩
      · rintro (⟨reason, row, rfl⟩ | ⟨r, x, fee, rest, ⟨eq, paid⟩, tail, rfl⟩)
        · exact Or.inl ⟨reason, row, rfl⟩
        · have same : x = t := eq
          subst x
          exact Or.inr ⟨r, s, fee, rest, ⟨rfl, paid⟩, (ih r s t rest).2 tail, rfl⟩

theorem hidden_bit_old_extensional (s t : Bool) :
    Extensional oldPricing (v := false) s t := by
  intro depth c
  constructor
  · intro e
    rw [ends_iff_exists_runs oldPricing c s e, ends_iff_exists_runs oldPricing c t e]
    exact exists_congr fun k => old_runs_iff c s t e k
  · intro budget
    simp only [safe_initial_iff]
    constructor
    · intro safe state eq e k run
      subst state
      exact safe s rfl e k ((old_runs_iff c s t e k).2 run)
    · intro safe state eq e k run
      subst state
      exact safe t rfl e k ((old_runs_iff c s t e k).1 run)

private inductive Port : Bool → Type where
  | choose : Port false
  | finish : Port true

private def frameRow {phase : Bool} (f : Bool) : Port phase → Outcome → Prop
  | .choose, .inl _ => True
  | .choose, .inr _ => False
  | .finish, .inl ⟨_, g⟩ => f = false ∧ g = f
  | .finish, .inr reason => f = true ∧ reason = f

private def frame : Frame oldInterface where
  View := Bool
  State _ := Bool
  OldCommand _ phase := if phase then Unit else Empty
  projectOld _ := ()
  Command _ phase := Port phase
  Response _ := Unit
  next _ := true
  Terminal := Bool
  row f a o := frameRow f a o
  total := by
    intro v phase f a
    cases a with
    | choose => exact ⟨.inl ⟨(), f⟩, trivial⟩
    | finish =>
        cases f with
        | false => exact ⟨.inl ⟨(), false⟩, rfl, rfl⟩
        | true => exact ⟨.inr true, rfl, rfl⟩

private def finish : Client frame.link 1 (true, true) :=
  .act (.inr .finish) fun _ => .halt true

private def callOld : Client frame.link 2 (false, true) :=
  .act (.inl ()) fun _ => finish

private def test : Client frame.link 3 (false, false) :=
  .act (.inr .choose) fun _ => callOld

/-- The very same reply can lead to a verdict or a frame source ending through
the two actual writebacks. An intervening old row may also terminate the source. -/
theorem stateful_frame_writebacks (s : Bool) :
    Runs (frame.pricing oldPricing) test (s, false) (.verdict true) 4 ∧
    Runs (frame.pricing oldPricing) test (s, false) (.source (.inr true)) 4 ∧
    Runs (frame.pricing oldPricing) test (s, false) (.source (.inl true)) 4 := by
  refine ⟨?_, ?_, ?_⟩
  · refine Or.inr ⟨(), (s, false), 0, 4, ⟨.inl ⟨(), false⟩, trivial, rfl, rfl⟩, ?_, rfl⟩
    refine Or.inr ⟨(), (s, false), 4, 0, ⟨.inl ⟨(), s⟩, ⟨rfl, rfl⟩, rfl⟩, ?_, rfl⟩
    exact Or.inr ⟨(), (s, false), 0, 0, ⟨.inl ⟨(), false⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · refine Or.inr ⟨(), (s, true), 0, 4, ⟨.inl ⟨(), true⟩, trivial, rfl, rfl⟩, ?_, rfl⟩
    refine Or.inr ⟨(), (s, true), 4, 0, ⟨.inl ⟨(), s⟩, ⟨rfl, rfl⟩, rfl⟩, ?_, rfl⟩
    exact Or.inl ⟨.inr true, ⟨.inr true, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  · refine Or.inr ⟨(), (s, false), 0, 4, ⟨.inl ⟨(), false⟩, trivial, rfl, rfl⟩, ?_, rfl⟩
    exact Or.inl ⟨.inl true, ⟨.inr true, ⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem stateful_frame_preserves :
    Extensional (frame.pricing oldPricing) (v := (false, false)) (false, false) (true, false) :=
  preserves_extensional (F := frame) (w := (false, false)) oldPricing
    (hidden_bit_old_extensional false true) false

private def leakyLink : Interface :=
  { frame.link with
    row s a o :=
      match a, o with
      | .inl a, o => frame.link.row s (.inl a) o
      | .inr _, o => o = .inr (.inr s.1)
    total := by
      intro v s a
      cases a with
      | inl a => exact frame.link.total s (.inl a)
      | inr _ => exact ⟨_, rfl⟩ }

private def leakyPricing : Pricing leakyLink where
  priced s a o k :=
    match a, o with
    | .inl a, o => (frame.pricing oldPricing).priced s (.inl a) o k
    | .inr _, o => o = .inr (.inr s.1) ∧ k = 0
  project := by
    intro v s a o
    cases a with
    | inl a => exact (frame.pricing oldPricing).project s (.inl a) o
    | inr _ => exact ⟨fun row => ⟨0, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

private def readBit : Client leakyLink 1 (false, false) :=
  .act (.inr .choose) fun _ => .halt false

/-- A zero-fee source exit whose reason reads the old bit separates two roots
with identical support and all-budget behavior in the old interface. -/
theorem hidden_bit_free_source_separates :
    Extensional oldPricing (v := false) false true ∧
    Runs leakyPricing readBit (true, false) (.source (.inr true)) 0 ∧
    ¬ readBit.Ends (false, false) (.source (.inr true)) := by
  refine ⟨hidden_bit_old_extensional false true, Or.inl ⟨.inr true, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro (⟨reason, row, eq⟩ | ⟨r, s, row, _⟩)
  · have same : reason = .inr false := Sum.inr.inj row
    subst reason
    cases eq
  · cases row

end Minerva.Transition.IndependentFreeExtensionExamples

/-- info: 'Minerva.Transition.IndependentFreeExtensionExamples.hidden_bit_old_extensional' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtensionExamples.hidden_bit_old_extensional

/-- info: 'Minerva.Transition.IndependentFreeExtensionExamples.stateful_frame_writebacks' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtensionExamples.stateful_frame_writebacks

/-- info: 'Minerva.Transition.IndependentFreeExtensionExamples.stateful_frame_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtensionExamples.stateful_frame_preserves

/-- info: 'Minerva.Transition.IndependentFreeExtensionExamples.hidden_bit_free_source_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtensionExamples.hidden_bit_free_source_separates

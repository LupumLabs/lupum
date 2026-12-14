import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Independent free authority extensions

A linked interface pairs an old view and state with a frame view and state.
Public menus select retained old commands by projection. An old call preserves
the entire frame, while a frame call reads only the public old view and acts on
the frame. Source reasons retain their origin.

An erasure resolves actual frame rows and preserves their chosen successors.
Its leaves record the linked verdict or frame source reason. A Boolean coloring
of these leaves gives an old typed query. Exact run coverage after coloring
yields support equivalence and all-budget equivalence for the linked roots.
The family of erasures is given by a relation on trees. The arguments use
the finite depth bound and allow infinite carriers.
-/

namespace Minerva.Transition.IndependentFreeExtension

open TypedExitTesting PairedRowSpend

universe i
variable {I : Interface.{i}}

/-- Only the public old view and the frame view can affect either menu. The
frame's row relation receives its own state and the typed frame command. -/
structure Frame (I : Interface.{i}) where
  View : Type i
  State : View → Type i
  OldCommand : I.View → View → Type i
  projectOld : {v : I.View} → {f : View} → OldCommand v f → I.Command v
  Command : I.View → View → Type i
  Response : {v : I.View} → {f : View} → Command v f → Type i
  next : {v : I.View} → {f : View} → {a : Command v f} → Response a → View
  Terminal : Type i
  row : {v : I.View} → {f : View} → State f → (a : Command v f) →
    ((Σ r : Response a, State (next r)) ⊕ Terminal) → Prop
  total : ∀ {v : I.View} {f : View} (s : State f) (a : Command v f), ∃ o, row s a o

namespace Frame

variable (F : Frame I)

private abbrev LinkedView := I.View × F.View

private abbrev LinkedState (w : F.LinkedView) := I.State w.1 × F.State w.2

private abbrev LinkedCommand (w : F.LinkedView) := F.OldCommand w.1 w.2 ⊕ F.Command w.1 w.2

private def linkedResponse {w : F.LinkedView} : F.LinkedCommand w → Type i
  | .inl a => I.Response (F.projectOld a)
  | .inr a => F.Response a

private def linkedNext {w : F.LinkedView} {a : F.LinkedCommand w} (r : F.linkedResponse a) :
    F.LinkedView :=
  match a, r with
  | .inl a, r => (I.next (command := F.projectOld a) r, w.2)
  | .inr a, r => (w.1, F.next (a := a) r)

private abbrev OldOutcome {v : I.View} (a : I.Command v) :=
  (Σ r : I.Response a, I.State (I.next r)) ⊕ I.Terminal

private abbrev FrameOutcome {w : F.LinkedView} (a : F.Command w.1 w.2) :=
  (Σ r : F.Response a, F.State (F.next r)) ⊕ F.Terminal

private abbrev Outcome {w : F.LinkedView} (a : F.LinkedCommand w) :=
  (Σ r : F.linkedResponse a, F.LinkedState (F.linkedNext r)) ⊕ (I.Terminal ⊕ F.Terminal)

private def embedOld {w : F.LinkedView} {a : F.OldCommand w.1 w.2}
    (f : F.State w.2) : OldOutcome (F.projectOld a) → F.Outcome (.inl a)
  | .inl ⟨r, t⟩ => .inl ⟨r, (t, f)⟩
  | .inr reason => .inr (.inl reason)

private def embedFrame {w : F.LinkedView} {a : F.Command w.1 w.2}
    (s : I.State w.1) : F.FrameOutcome a → F.Outcome (.inr a)
  | .inl ⟨r, g⟩ => .inl ⟨r, (s, g)⟩
  | .inr reason => .inr (.inr reason)

def link : Interface where
  View := F.LinkedView
  State := F.LinkedState
  Command := F.LinkedCommand
  Response := F.linkedResponse
  next := F.linkedNext
  Terminal := I.Terminal ⊕ F.Terminal
  row s a o :=
    match a, o with
    | .inl a, o => ∃ old, I.row s.1 (F.projectOld a) old ∧ F.embedOld s.2 old = o
    | .inr a, o => ∃ fresh, F.row s.2 a fresh ∧ F.embedFrame s.1 fresh = o
  total := by
    intro w s a
    cases a with
    | inl a =>
        obtain ⟨o, row⟩ := I.total s.1 (F.projectOld a)
        exact ⟨_, o, row, rfl⟩
    | inr a =>
        obtain ⟨o, row⟩ := F.total s.2 a
        exact ⟨_, o, row, rfl⟩

/-- Each retained row keeps its original fee. Every frame row is free. -/
def pricing (p : Pricing I) : Pricing F.link where
  priced s a o k :=
    match a, o with
    | .inl a, o => ∃ old, p.priced s.1 (F.projectOld a) old k ∧ F.embedOld s.2 old = o
    | .inr a, o => ∃ fresh, F.row s.2 a fresh ∧ F.embedFrame s.1 fresh = o ∧ k = 0
  project := by
    intro w s a o
    cases a with
    | inl a =>
        constructor
        · rintro ⟨old, row, eq⟩
          obtain ⟨k, paid⟩ := (p.project _ _ _).1 row
          exact ⟨k, old, paid, eq⟩
        · rintro ⟨k, old, paid, eq⟩
          exact ⟨old, (p.project _ _ _).2 ⟨k, paid⟩, eq⟩
    | inr a =>
        exact ⟨fun ⟨fresh, row, eq⟩ => ⟨0, fresh, row, eq, rfl⟩,
          fun ⟨_, fresh, row, eq, _⟩ => ⟨fresh, row, eq⟩⟩

end Frame

/-- Decorations distinguish ordinary verdict leaves from erased frame exits.
Old source exits still come from the original rows when a query runs. -/
inductive Decorated (I : Interface.{i}) (Terminal : Type i) : Nat → I.View → Type i where
  | halt {d : Nat} {v : I.View} (leaf : Bool ⊕ Terminal) : Decorated I Terminal d v
  | act {d : Nat} {v : I.View} (a : I.Command v)
      (b : (r : I.Response a) → Decorated I Terminal d (I.next r)) :
      Decorated I Terminal (d + 1) v

namespace Decorated

variable {T : Type i} {d : Nat} {v : I.View}

/-- Increase the depth bound without adding a command. -/
def weaken : {d : Nat} → {v : I.View} → Decorated I T d v → Decorated I T (d + 1) v
  | _, _, .halt leaf => .halt leaf
  | _, _, .act a b => .act a fun r => (b r).weaken

def query (color : Bool ⊕ T → Bool) :
    {d : Nat} → {v : I.View} → Decorated I T d v → Client I d v
  | _, _, .halt leaf => .halt (color leaf)
  | _, _, .act a b => .act a fun r => (b r).query color

theorem runs_query_weaken_iff (p : Pricing I) (color : Bool ⊕ T → Bool)
    (tree : Decorated I T d v) (s : I.State v) (e : Ending I.Terminal) (k : Nat) :
    Runs p (tree.weaken.query color) s e k ↔ Runs p (tree.query color) s e k := by
  induction tree generalizing k with
  | halt leaf => rfl
  | act a b ih =>
      constructor
      · rintro (terminal | ⟨r, t, fee, rest, row, run, rfl⟩)
        · exact Or.inl terminal
        · exact Or.inr ⟨r, t, fee, rest, row, (ih r t rest).1 run, rfl⟩
      · rintro (terminal | ⟨r, t, fee, rest, row, run, rfl⟩)
        · exact Or.inl terminal
        · exact Or.inr ⟨r, t, fee, rest, row, (ih r t rest).2 run, rfl⟩

end Decorated

variable {F : Frame I}

/-- An erasure keeps all old reply children. It selects an actual frame row
and, for a return, erases its child from the selected writeback. -/
inductive Erases (F : Frame I) : {d : Nat} → {w : F.link.View} →
    Client F.link d w → F.State w.2 → Decorated I F.Terminal d w.1 → Prop where
  | halt {d : Nat} {w : F.link.View} (f : F.State w.2) (pass : Bool) :
      Erases F (Client.halt (depth := d) (view := w) pass) f (.halt (.inl pass))
  | old {d : Nat} {w : F.link.View} (f : F.State w.2) (a : F.OldCommand w.1 w.2)
      (b : (r : I.Response (F.projectOld a)) → Client F.link d (I.next r, w.2))
      (trees : (r : I.Response (F.projectOld a)) → Decorated I F.Terminal d (I.next r))
      (children : ∀ r, Erases F (b r) f (trees r)) :
      Erases F (.act (.inl a) b) f (.act (F.projectOld a) trees)
  | returns {d : Nat} {w : F.link.View} (f : F.State w.2) (a : F.Command w.1 w.2)
      (b : (r : F.Response a) → Client F.link d (w.1, F.next r))
      (r : F.Response a) (g : F.State (F.next r)) (row : F.row f a (.inl ⟨r, g⟩))
      {tree : Decorated I F.Terminal d w.1} (child : Erases F (b r) g tree) :
      Erases F (.act (.inr a) b) f tree.weaken
  | source {d : Nat} {w : F.link.View} (f : F.State w.2) (a : F.Command w.1 w.2)
      (b : (r : F.Response a) → Client F.link d (w.1, F.next r))
      (reason : F.Terminal) (row : F.row f a (.inr reason)) :
      Erases F (.act (.inr a) b) f (.halt (.inr reason))

variable {d : Nat} {w : F.link.View}

/-- Totality fills every old reply branch, including unreachable branches. -/
theorem exists_erasure (c : Client F.link d w) (f : F.State w.2) :
    ∃ tree, Erases F c f tree := by
  induction c with
  | halt pass => exact ⟨_, .halt f pass⟩
  | act a b ih =>
      cases a with
      | inl a =>
          obtain ⟨trees, children⟩ := Classical.axiomOfChoice (fun r => ih r f)
          exact ⟨_, .old f a b trees children⟩
      | inr a =>
          obtain ⟨out, row⟩ := F.total f a
          rcases out with ⟨r, g⟩ | reason
          · obtain ⟨tree, child⟩ := ih r g
            exact ⟨_, .returns f a b r g row child⟩
          · exact ⟨_, .source f a b reason row⟩

/-- Interpret a linked ending as an old query's observation. Old terminal
reasons stay source endings and cannot be mistaken for a Boolean marker. -/
def observe (color : Bool ⊕ F.Terminal → Bool) :
    Ending F.link.Terminal → Ending I.Terminal
  | .verdict pass => .verdict (color (.inl pass))
  | .source (.inl reason) => .source reason
  | .source (.inr reason) => .verdict (color (.inr reason))

/-- A linked run fixes just its realized frame choices. Every other old child
can be completed by any legal erasure at that public reply and frame state. -/
theorem erase_run (p : Pricing I) (color : Bool ⊕ F.Terminal → Bool)
    (c : Client F.link d w) (s : I.State w.1) (f : F.State w.2)
    (e : Ending F.link.Terminal) (k : Nat) (run : Runs (F.pricing p) c (s, f) e k) :
    ∃ tree, Erases F c f tree ∧ Runs p (tree.query color) s (observe color e) k := by
  classical
  induction c generalizing k with
  | halt pass =>
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨_, .halt f pass, rfl, rfl⟩
  | act a b ih =>
      cases a with
      | inl a =>
          obtain ⟨trees, children⟩ := Classical.axiomOfChoice (fun r => exists_erasure (b r) f)
          rcases run with ⟨reason, ⟨old, row, eq⟩, rfl⟩ |
            ⟨r, t, fee, rest, ⟨old, row, eq⟩, tail, rfl⟩
          · rcases old with ⟨r, t⟩ | reason'
            · cases eq
            · cases eq
              exact ⟨_, .old f a b trees children, Or.inl ⟨reason', row, rfl⟩⟩
          · rcases old with ⟨r', t'⟩ | reason
            · cases eq
              obtain ⟨tree, child, erased⟩ := ih r t' f rest tail
              let chosen := Function.update trees r tree
              have chosenChildren (q) : Erases F (b q) f (chosen q) := by
                by_cases hq : q = r
                · subst q
                  simpa only [chosen, Function.update_self] using child
                · simpa only [chosen, Function.update_of_ne hq] using children q
              refine ⟨_, .old f a b chosen chosenChildren, Or.inr ⟨r, t', fee, rest, row, ?_, rfl⟩⟩
              change Runs p ((chosen r).query color) t' (observe color e) rest
              simpa only [chosen, Function.update_self] using erased
            · cases eq
      | inr a =>
          rcases run with ⟨reason, ⟨fresh, row, eq, rfl⟩, rfl⟩ |
            ⟨r, t, fee, rest, ⟨fresh, row, eq, rfl⟩, tail, total⟩
          · rcases fresh with ⟨r, g⟩ | reason'
            · cases eq
            · cases eq
              exact ⟨_, .source f a b reason' row, rfl, rfl⟩
          · rcases fresh with ⟨r', g⟩ | reason
            · cases eq
              simp only [Nat.zero_add] at total
              subst k
              obtain ⟨tree, child, erased⟩ := ih r s g rest tail
              exact ⟨_, .returns f a b r g row child, (Decorated.runs_query_weaken_iff ..).2 erased⟩
            · cases eq

/-- A run of an erased query can be decorated with precisely its selected
frame rows. The inherited old rows stay available at every frame state. -/
theorem decorate_run (p : Pricing I) (color : Bool ⊕ F.Terminal → Bool)
    {c : Client F.link d w} {f : F.State w.2} {tree : Decorated I F.Terminal d w.1}
    (erases : Erases F c f tree) (s : I.State w.1)
    (e : Ending I.Terminal) (k : Nat) (run : Runs p (tree.query color) s e k) :
    ∃ e', Runs (F.pricing p) c (s, f) e' k ∧ e = observe color e' := by
  induction erases generalizing k with
  | halt f pass =>
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨.verdict pass, ⟨rfl, rfl⟩, rfl⟩
  | old f a b trees children ih =>
      rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, fee, rest, row, tail, rfl⟩
      · exact ⟨.source (.inl reason), Or.inl ⟨.inl reason, ⟨_, row, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨ending, tail', eq⟩ := ih r t rest tail
        exact ⟨ending, Or.inr ⟨r, (t, f), fee, rest, ⟨_, row, rfl⟩, tail', rfl⟩, eq⟩
  | returns f a b r g row child ih =>
      obtain ⟨ending, tail, eq⟩ := ih s k ((Decorated.runs_query_weaken_iff ..).1 run)
      exact ⟨ending, Or.inr ⟨r, (s, g), 0, k, ⟨_, row, rfl, rfl⟩, tail, (Nat.zero_add k).symm⟩, eq⟩
  | source f a b reason row =>
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨.source (.inr reason), Or.inl ⟨.inr reason, ⟨_, row, rfl, rfl⟩, rfl⟩, rfl⟩

theorem runs_color_iff (p : Pricing I) (color : Bool ⊕ F.Terminal → Bool)
    (c : Client F.link d w) (s : I.State w.1) (f : F.State w.2) (e : Ending I.Terminal) (k : Nat) :
    (∃ e', Runs (F.pricing p) c (s, f) e' k ∧ e = observe color e') ↔
      ∃ tree, Erases F c f tree ∧ Runs p (tree.query color) s e k := by
  constructor
  · rintro ⟨e', run, rfl⟩
    exact erase_run p color c s f e' k run
  · rintro ⟨tree, erases, run⟩
    exact decorate_run p color erases s e k run

private def leafEnding : Bool ⊕ F.Terminal → Ending F.link.Terminal
  | .inl pass => .verdict pass
  | .inr reason => .source (.inr reason)

/-- One marked query distinguishes the selected leaf kind. Old source reasons
remain observable directly, even when all leaves are colored false. -/
noncomputable def marker (e : Ending F.link.Terminal) (leaf : Bool ⊕ F.Terminal) : Bool :=
  @decide (leafEnding leaf = e) (Classical.propDecidable _)

theorem observe_marker_eq_iff (e e' : Ending F.link.Terminal) :
    observe (marker e) e = observe (marker e) e' ↔ e' = e := by
  classical
  rcases e with pass | (reason | reason) <;>
    rcases e' with pass' | (reason' | reason') <;>
      simp [observe, marker, leafEnding]
  exact ⟨fun eq => congrArg Sum.inl eq.symm, fun eq => (Sum.inl.inj eq).symm⟩

/-- Exact coverage at a selected linked ending and spend. Decorations make the
old query's selected observation unique to that ending. -/
theorem runs_iff_erased (p : Pricing I) (c : Client F.link d w)
    (s : I.State w.1) (f : F.State w.2) (e : Ending F.link.Terminal) (k : Nat) :
    Runs (F.pricing p) c (s, f) e k ↔
      ∃ tree, Erases F c f tree ∧
        Runs p (tree.query (marker e)) s (observe (marker e) e) k := by
  refine Iff.trans ?_ (runs_color_iff p (marker e) c s f (observe (marker e) e) k)
  constructor
  · exact fun run => ⟨e, run, rfl⟩
  · rintro ⟨e', run, eq⟩
    obtain rfl := (observe_marker_eq_iff e e').1 eq
    exact run

theorem ends_iff_erased (p : Pricing I) (c : Client F.link d w)
    (s : I.State w.1) (f : F.State w.2) (e : Ending F.link.Terminal) :
    c.Ends (s, f) e ↔
      ∃ tree, Erases F c f tree ∧ (tree.query (marker e)).Ends s (observe (marker e) e) := by
  constructor
  · intro ends
    obtain ⟨k, run⟩ := (ends_iff_exists_runs (F.pricing p) ..).1 ends
    obtain ⟨tree, erases, run⟩ := (runs_iff_erased p c s f e k).1 run
    exact ⟨tree, erases, (ends_iff_exists_runs ..).2 ⟨k, run⟩⟩
  · rintro ⟨tree, erases, ends⟩
    obtain ⟨k, run⟩ := (ends_iff_exists_runs p ..).1 ends
    exact (ends_iff_exists_runs (F.pricing p) ..).2 ⟨k, (runs_iff_erased p ..).2 ⟨tree, erases, run⟩⟩

/-- A single coloring suffices for spend. Every erased run contributes to the
bound regardless of its ending, including an old or frame source ending. -/
theorem safe_iff_erased (p : Pricing I) (c : Client F.link d w)
    (s : I.State w.1) (f : F.State w.2) (budget : Nat) :
    Safe (F.pricing p) c (initial (· = (s, f))) budget ↔
      ∀ tree, Erases F c f tree →
        Safe p (tree.query (fun _ => false)) (initial (· = s)) budget := by
  simp only [safe_initial_iff]
  constructor
  · intro safe tree erases state eq e k run
    subst state
    obtain ⟨e', linked, _⟩ := decorate_run p (fun _ => false) erases s e k run
    exact safe _ rfl e' k linked
  · intro safe state eq e k run
    subst state
    obtain ⟨tree, erases, erased⟩ := erase_run p (fun _ => false) c s f e k run
    exact safe tree erases s rfl _ k erased

/-- Every bounded typed client sees equal ending support and satisfies the
same all-run budgets at the two initial states. -/
def Extensional (p : Pricing I) {v : I.View} (s t : I.State v) : Prop :=
  ∀ {depth : Nat} (c : Client I depth v),
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
    (∀ budget, Safe p c (initial (· = s)) budget ↔ Safe p c (initial (· = t)) budget)

/-- Theorem E for a common independent frame, including free source exits. -/
theorem preserves_extensional (p : Pricing I) {s t : I.State w.1}
    (old : Extensional p s t) (f : F.State w.2) :
    Extensional (F.pricing p) (s, f) (t, f) := by
  intro depth c
  constructor
  · intro e
    rw [ends_iff_erased p c s f e, ends_iff_erased p c t f e]
    exact exists_congr fun tree => and_congr_right fun _ => (old _).1 _
  · intro budget
    rw [safe_iff_erased p c s f budget, safe_iff_erased p c t f budget]
    exact forall_congr' fun tree => forall_congr' fun _ => (old _).2 budget

end Minerva.Transition.IndependentFreeExtension

/-- info: 'Minerva.Transition.IndependentFreeExtension.Frame.link' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.Frame.link

/-- info: 'Minerva.Transition.IndependentFreeExtension.Frame.pricing' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.Frame.pricing

/-- info: 'Minerva.Transition.IndependentFreeExtension.Decorated.query' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.Decorated.query

/-- info: 'Minerva.Transition.IndependentFreeExtension.Decorated.runs_query_weaken_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.Decorated.runs_query_weaken_iff

/-- info: 'Minerva.Transition.IndependentFreeExtension.exists_erasure' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.exists_erasure

/-- info: 'Minerva.Transition.IndependentFreeExtension.erase_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.erase_run

/-- info: 'Minerva.Transition.IndependentFreeExtension.decorate_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.decorate_run

/-- info: 'Minerva.Transition.IndependentFreeExtension.runs_color_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.runs_color_iff

/-- info: 'Minerva.Transition.IndependentFreeExtension.marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.marker

/-- info: 'Minerva.Transition.IndependentFreeExtension.observe_marker_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.observe_marker_eq_iff

/-- info: 'Minerva.Transition.IndependentFreeExtension.runs_iff_erased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.runs_iff_erased

/-- info: 'Minerva.Transition.IndependentFreeExtension.ends_iff_erased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.ends_iff_erased

/-- info: 'Minerva.Transition.IndependentFreeExtension.safe_iff_erased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.safe_iff_erased

/-- info: 'Minerva.Transition.IndependentFreeExtension.preserves_extensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.IndependentFreeExtension.preserves_extensional

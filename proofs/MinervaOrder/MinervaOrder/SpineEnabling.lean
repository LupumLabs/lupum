import MinervaOrder.SpineOccurrences

/-!
# Enabling-preserving occurrence correspondence

An evidence node owns its whole outgoing relation. A matched execution chooses
one next node before transporting any pending occurrence. This is the atomic
ep-bisimulation contract of van Glabbeek, Höfner and Wang, Definition 8 (2021),
with a constructive choice of successor evidence. Nodes need not be unique at
a state pair, and outgoing matches need not be bijective.
-/

namespace MinervaOrder.Spine.OccurrenceSystem

universe u v w x y n

variable {S : Type u} {Q : Type x} {A : Type v}
variable (T : OccurrenceSystem.{u, v, w} S A) (U : OccurrenceSystem.{x, v, y} Q A)

structure Enabling (R : T.Successors) (V : U.Successors) where
  Node : S → Q → Type n
  relate : {s : S} → {q : Q} → Node s q → T.Step s → U.Step q → Prop
  left_total : ∀ {s q} (c : Node s q) (e : T.Step s), ∃ f, relate c e f
  right_total : ∀ {s q} (c : Node s q) (f : U.Step q), ∃ e, relate c e f
  labels : ∀ {s q} (c : Node s q) {e f}, relate c e f → T.label e = U.label f
  next : ∀ {s q} (c : Node s q) (e : T.Step s) (f : U.Step q),
    relate c e f → Node (T.target e) (U.target f)
  forward : ∀ {s q} (c : Node s q) {e f} (he : relate c e f)
    {p k} (_ : relate c p k) {r}, R.after p e r →
      ∃ h, V.after k f h ∧ relate (next c e f he) r h
  backward : ∀ {s q} (c : Node s q) {e f} (he : relate c e f)
    {p k} (_ : relate c p k) {h}, V.after k f h →
      ∃ r, R.after p e r ∧ relate (next c e f he) r h

namespace Enabling

variable {T U} {R : T.Successors} {V : U.Successors}
variable (C : Enabling.{u, v, w, x, y, n} T U R V)

theorem bisimulation :
    Bisimulation T.system U.system (fun s q => Nonempty (C.Node s q)) := by
  constructor
  · rintro s q ⟨c⟩ a s' ⟨e, he, ht⟩
    obtain ⟨f, hf⟩ := C.left_total c e
    subst s'
    exact ⟨U.target f, ⟨f, (C.labels c hf).symm.trans he, rfl⟩, ⟨C.next c e f hf⟩⟩
  · rintro q s ⟨c⟩ a q' ⟨f, hf, ht⟩
    obtain ⟨e, he⟩ := C.right_total c f
    subst q'
    exact ⟨T.target e, ⟨e, (C.labels c he).trans hf, rfl⟩, ⟨C.next c e f he⟩⟩

theorem terminal_iff {s q} (c : C.Node s q) :
    T.system.Terminal s ↔ U.system.Terminal q :=
  C.bisimulation.terminal_iff ⟨c⟩

theorem survives_iff {s q} (c : C.Node s q) {e f p k}
    (he : C.relate c e f) (hp : C.relate c p k) :
    (∃ r, R.after p e r) ↔ ∃ h, V.after k f h := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h, hh, _⟩ := C.forward c he hp hr
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    obtain ⟨r, hr, _⟩ := C.backward c he hp hh
    exact ⟨r, hr⟩

/-- Conflicting copies remain conflicting when their source occurrence consumes itself. -/
theorem copies_conflict {s q} (c : C.Node s q) {e f g}
    (hf : C.relate c e f) (hg : C.relate c e g)
    (consumed : ¬∃ r, R.after e e r) : ¬∃ h, V.after f g h :=
  fun survives => consumed ((C.survives_iff c hg hf).mpr survives)

/-- Independent source occurrences cannot share one self-consuming representative. -/
theorem distinct_lifts {s q} (c : C.Node s q) {e p f g}
    (he : C.relate c e f) (hp : C.relate c p g)
    (survives : ∃ r, R.after p e r) (consumed : ¬∃ h, V.after f f h) : g ≠ f := by
  rintro rfl
  exact consumed ((C.survives_iff c he hp).mp survives)

/-- Optional provenance for occurrence-sensitive diagnostics; target copies remain allowed. -/
def FunctionalSource : Prop :=
  ∀ {s q} (c : C.Node s q) {e p f}, C.relate c e f → C.relate c p f → e = p

def symm : Enabling U T V R where
  Node q s := C.Node s q
  relate c f e := C.relate c e f
  left_total := C.right_total
  right_total := C.left_total
  labels := by
    intro s q c e f h
    exact (C.labels c h).symm
  next c f e h := C.next c e f h
  forward := by
    intro s q c e f he p k hp h hh
    obtain ⟨r, hr, hrel⟩ := C.backward c he hp hh
    exact ⟨r, hr, hrel⟩
  backward := by
    intro s q c e f he p k hp r hr
    obtain ⟨h, hh, hrel⟩ := C.forward c he hp hr
    exact ⟨h, hh, hrel⟩

/-- A passive target observer adds no physical premise or history-equality requirement. -/
def withMonitor {D : Type*} (update : (q : Q) → D → U.Step q → D) :
    Enabling T (U.withMonitor update) R (V.withMonitor update) where
  Node s q := C.Node s q.1
  relate c e f := C.relate c e f
  left_total := C.left_total
  right_total := C.right_total
  labels := by
    intro s q c e f h
    exact C.labels c h
  next c e f h := C.next c e f h
  forward := by
    intro s q c e f he p k hp r hr
    exact C.forward c he hp hr
  backward := by
    intro s q c e f he p k hp h hh
    exact C.backward c he hp hh

theorem withMonitor_functional {D : Type*} (update : (q : Q) → D → U.Step q → D)
    (functional : C.FunctionalSource) : (C.withMonitor update).FunctionalSource := by
  intro s q c e p f he hp
  exact functional c he hp

end Enabling

end MinervaOrder.Spine.OccurrenceSystem

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.bisimulation

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.terminal_iff

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.survives_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.survives_iff

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.copies_conflict' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.copies_conflict

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.distinct_lifts' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.distinct_lifts

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.symm

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.withMonitor' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.withMonitor

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.withMonitor_functional' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.withMonitor_functional

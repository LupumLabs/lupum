import MinervaOrder.PetriSacrum
import MinervaOrder.SpineReduction
import MinervaOrder.SpineRelabel

/-!
# Resource certificates and exact monitors

Decoding is defined only on reachable markings. Every transition copy is
sound, and every source successor lifts from each represented marking.
Monitoring uses the decoded endpoints and the logical label atomically.
-/

namespace MinervaOrder.PetriNet

open Spine

variable {P T S A Q : Type*}

def ReachableMarking (N : Net P T) := {m : P → ℕ // Reachable N m}

namespace ReachableMarking

def start (N : Net P T) : ReachableMarking N := ⟨N.initial, [], .nil _⟩

def advance {N : Net P T} (m : ReachableMarking N) (t : T)
    (enabled : Enabled N m.1 t) : ReachableMarking N :=
  ⟨fire N m.1 t enabled, by
    obtain ⟨w, run⟩ := m.2
    exact ⟨w ++ [t], run.append (.cons t enabled (.nil _))⟩⟩

def system (N : Net P T) : LTS (ReachableMarking N) T :=
  ⟨fun m t m' => (PetriNet.system N).step m.1 t m'.1⟩

theorem step_iff {N : Net P T} (m m' : ReachableMarking N) (t : T) :
    (system N).step m t m' ↔ ∃ h : Enabled N m.1 t, m' = m.advance t h := by
  constructor
  · rintro ⟨h, heq⟩
    exact ⟨h, Subtype.ext heq⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩

theorem path_iff_runs {N : Net P T} (m m' : ReachableMarking N) (w : List T) :
    (system N).Path w m m' ↔ Runs N m.1 w m'.1 := by
  constructor
  · intro path
    induction path with
    | nil m => exact .nil _
    | cons step _ ih =>
      obtain ⟨h, rfl⟩ := (step_iff _ _ _).mp step
      exact .cons _ h ih
  · intro run
    have lift : ∀ {m₀ m₁ : P → ℕ} {v : List T}, Runs N m₀ v m₁ →
        ∀ (x y : ReachableMarking N), x.1 = m₀ → y.1 = m₁ → (system N).Path v x y := by
      intro m₀ m₁ v hrun
      induction hrun with
      | nil m =>
        intro x y hx hy
        exact (Subtype.ext (hx.trans hy.symm)) ▸ LTS.Path.nil x
      | @cons m v m' t enabled tail ih =>
        intro x y hx hy
        have h : Enabled N x.1 t := hx ▸ enabled
        refine LTS.Path.cons (q := x.advance t h)
          (show (system N).step x t (x.advance t h) from ⟨h, rfl⟩) ?_
        apply ih (x.advance t h) y _ hy
        funext p
        change x.1 p - N.pre p t + N.post p t = m p - N.pre p t + N.post p t
        rw [hx]
    exact lift run m m' rfl rfl

end ReachableMarking

/-- Copies retain all source successors; no label injectivity is required. -/
structure ResourceCertificate (N : Net P T) (source : LTS S A) (initial : S) where
  label : T → A
  decode : ReachableMarking N → S
  initial_eq : decode (.start N) = initial
  sound : ∀ m t (h : Enabled N m.1 t),
    source.step (decode m) (label t) (decode (m.advance t h))
  complete : ∀ m a s, source.step (decode m) a s →
    ∃ (t : T) (h : Enabled N m.1 t), label t = a ∧ decode (m.advance t h) = s

namespace ResourceCertificate

variable {N : Net P T} {source : LTS S A} {initial : S}

def system (C : ResourceCertificate N source initial) : LTS (ReachableMarking N) A :=
  (ReachableMarking.system N).relabel C.label

theorem bisimulation (C : ResourceCertificate N source initial) :
    Bisimulation C.system source (fun m s => C.decode m = s) := by
  constructor
  · rintro m s rfl a m' ⟨t, step, rfl⟩
    obtain ⟨h, rfl⟩ := (ReachableMarking.step_iff _ _ _).mp step
    exact ⟨_, C.sound m t h, rfl⟩
  · rintro s m rfl a s' step
    obtain ⟨t, h, rfl, heq⟩ := C.complete m a s' step
    exact ⟨m.advance t h, ⟨t, ⟨h, rfl⟩, rfl⟩, heq⟩

def observed (C : ResourceCertificate N source initial)
    (update : Q → S → A → S → Q) : LTS (ReachableMarking N × Q) A :=
  C.system.withMonitor (fun q m a m' => update q (C.decode m) a (C.decode m'))

def observe (C : ResourceCertificate N source initial) (z : ReachableMarking N × Q) : S × Q :=
  (C.decode z.1, z.2)

theorem observed_bisimulation (C : ResourceCertificate N source initial)
    (update : Q → S → A → S → Q) :
    Bisimulation (C.observed update) (source.withMonitor update)
      (fun z h => C.observe z = h) := by
  constructor
  · rintro z h rfl a z' step
    obtain ⟨s', hs, heq⟩ := C.bisimulation.1 rfl step.1
    refine ⟨C.observe z', ⟨?_, step.2⟩, rfl⟩
    change source.step (C.decode z.1) a (C.decode z'.1)
    rw [heq]
    exact hs
  · rintro h z rfl a h' step
    obtain ⟨m', hm, heq⟩ := C.bisimulation.2 rfl step.1
    refine ⟨(m', h'.2), ⟨hm, ?_⟩, Prod.ext heq rfl⟩
    change h'.2 = update z.2 (C.decode z.1) a (C.decode m')
    rw [heq]
    exact step.2

theorem observed_initial (C : ResourceCertificate N source initial) (q : Q) :
    C.observe (ReachableMarking.start N, q) = (initial, q) :=
  Prod.ext C.initial_eq rfl

theorem observed_path (C : ResourceCertificate N source initial)
    (update : Q → S → A → S → Q) {z z' : ReachableMarking N × Q} {w : List A}
    (path : (C.observed update).Path w z z') :
    (source.withMonitor update).Path w (C.observe z) (C.observe z') := by
  obtain ⟨h', hp, heq⟩ := (C.observed_bisimulation update).1.path rfl path
  exact heq ▸ hp

theorem observed_lift (C : ResourceCertificate N source initial)
    (update : Q → S → A → S → Q) (z : ReachableMarking N × Q) {h' : S × Q} {w : List A}
    (path : (source.withMonitor update).Path w (C.observe z) h') :
    ∃ z', (C.observed update).Path w z z' ∧ C.observe z' = h' :=
  (C.observed_bisimulation update).2.path rfl path

theorem observed_terminal_iff (C : ResourceCertificate N source initial)
    (update : Q → S → A → S → Q) (z : ReachableMarking N × Q) :
    (C.observed update).Terminal z ↔ (source.withMonitor update).Terminal (C.observe z) :=
  (C.observed_bisimulation update).terminal_iff rfl

end ResourceCertificate

/-- info: 'MinervaOrder.PetriNet.ReachableMarking.step_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ReachableMarking.step_iff
/-- info: 'MinervaOrder.PetriNet.ReachableMarking.path_iff_runs' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ReachableMarking.path_iff_runs
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.bisimulation
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.observed_bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.observed_bisimulation
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.observed_initial' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.observed_initial
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.observed_path' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.observed_path
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.observed_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.observed_lift
/-- info: 'MinervaOrder.PetriNet.ResourceCertificate.observed_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ResourceCertificate.observed_terminal_iff

end MinervaOrder.PetriNet

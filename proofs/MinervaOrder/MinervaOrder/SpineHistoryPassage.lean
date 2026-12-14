import MinervaOrder.SpinePassage

/-!
# Passage with retained sender histories

The existing passage retains the complete sender state as its handoff record.
Receiver states and labels live in a family indexed by the actual observation.
The subtype invariant binds that index to the archived terminal sender.
-/

namespace MinervaOrder.Spine.HistoryPassage

variable {S A O P : Type*} {R : O → Type*} {B : O → Type*}

inductive FiberStep (U : ∀ o, LTS (R o) (B o)) :
    (Σ o, R o) → (Σ o, B o) → (Σ o, R o) → Prop
  | step {o s t b} (transition : (U o).step s b t) :
      FiberStep U ⟨o, s⟩ ⟨o, b⟩ ⟨o, t⟩

def fiber (U : ∀ o, LTS (R o) (B o)) : LTS (Σ o, R o) (Σ o, B o) := ⟨FiberStep U⟩

variable {T : LTS S A} {U : ∀ o, LTS (R o) (B o)}
  {observe : S → O} {receive : ∀ o, R o}

private theorem fiber_reach_factor {o : O} {s : R o} {q : Σ o, R o}
    (h : (fiber U).Reach ⟨o, s⟩ q) : ∃ t, q = ⟨o, t⟩ ∧ (U o).Reach s t := by
  induction h with
  | refl => exact ⟨s, rfl, LTS.Reach.refl _ _⟩
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    obtain ⟨t, rfl, ht⟩ := ih
    cases ha with
    | step hs => exact ⟨_, rfl, ht.tail hs⟩

theorem fiber_reach_iff (o : O) (s t : R o) :
    (fiber U).Reach ⟨o, s⟩ ⟨o, t⟩ ↔ (U o).Reach s t := by
  constructor
  · intro h
    obtain ⟨u, heq, hu⟩ := fiber_reach_factor h
    cases Sigma.mk.inj_iff.mp heq with
    | intro _ hut => exact (eq_of_heq hut) ▸ hu
  · intro h
    induction h with
    | refl => exact LTS.Reach.refl _ _
    | tail _ hm ih =>
      obtain ⟨a, ha⟩ := hm
      exact ih.tail (.step ha)

theorem fiber_terminal_iff (o : O) (s : R o) :
    (fiber U).Terminal ⟨o, s⟩ ↔ (U o).Terminal s := by
  constructor
  · intro ht a t hs
    exact ht ⟨o, a⟩ ⟨o, t⟩ (.step hs)
  · intro ht a t hs
    cases hs with
    | step hs => exact ht _ _ hs

def raw (T : LTS S A) (U : ∀ o, LTS (R o) (B o)) (observe : S → O)
    (receive : ∀ o, R o) :=
  Passage.system T (fiber U) id (fun s => ⟨observe s, receive (observe s)⟩)

def Valid (T : LTS S A) (observe : S → O) : Passage.State S S (Σ o, R o) → Prop
  | .upstream _ => True
  | .downstream sender receiver => T.Terminal sender ∧ receiver.1 = observe sender

def State (T : LTS S A) (observe : S → O) (R : O → Type*) :=
  {q : Passage.State S S (Σ o, R o) // Valid T observe q}

def upstream (s : S) : State T observe R := ⟨.upstream s, trivial⟩

/-- The receiver argument cannot come from a different import fiber. -/
def downstream (s : S) (terminal : T.Terminal s) (r : R (observe s)) : State T observe R :=
  ⟨.downstream s ⟨observe s, r⟩, terminal, rfl⟩

def system (T : LTS S A) (U : ∀ o, LTS (R o) (B o)) (observe : S → O)
    (receive : ∀ o, R o) : LTS (State T observe R) (Passage.Label A (Σ o, B o)) :=
  ⟨fun p a q => (raw T U observe receive).step p.1 a q.1⟩

theorem valid_step {p q : Passage.State S S (Σ o, R o)} {a : Passage.Label A (Σ o, B o)}
    (hp : Valid T observe p) (hs : (raw T U observe receive).step p a q) :
    Valid T observe q := by
  cases hs with
  | upstream _ => trivial
  | handoff ht => exact ⟨ht, rfl⟩
  | downstream hs =>
    cases hs
    exact hp

theorem projection : Bisimulation (system T U observe receive) (raw T U observe receive)
    (fun p q => p.1 = q) := by
  constructor
  · rintro p _ rfl a q hs
    exact ⟨q.1, hs, rfl⟩
  · rintro _ p rfl a q hs
    exact ⟨⟨q, valid_step p.2 hs⟩, hs, rfl⟩

theorem path_iff (p q : State T observe R) (w : List (Passage.Label A (Σ o, B o))) :
    (system T U observe receive).Path w p q ↔ (raw T U observe receive).Path w p.1 q.1 := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := projection.1.path rfl h
    exact hr
  · intro h
    obtain ⟨r, hr, heq⟩ := projection.2.path rfl h
    exact Subtype.ext heq ▸ hr

theorem reach_iff (p q : State T observe R) :
    (system T U observe receive).Reach p q ↔ (raw T U observe receive).Reach p.1 q.1 := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := projection.1.reach rfl h
    exact hr
  · intro h
    obtain ⟨r, hr, heq⟩ := projection.2.reach rfl h
    exact Subtype.ext heq ▸ hr

theorem upstream_not_terminal (s : S) :
    ¬(system T U observe receive).Terminal (upstream s) := by
  intro ht
  exact Passage.upstream_not_terminal s ((projection.terminal_iff rfl).mp ht)

theorem downstream_terminal_iff (s : S) (ht : T.Terminal s) (r : R (observe s)) :
    (system T U observe receive).Terminal (downstream s ht r) ↔
      (U (observe s)).Terminal r := by
  exact (projection.terminal_iff rfl).trans
    ((Passage.downstream_terminal_iff s _).trans (fiber_terminal_iff _ _))

theorem reach_downstream_iff (s z : S) (hz : T.Terminal z) (r : R (observe z)) :
    (system T U observe receive).Reach (upstream s) (downstream z hz r) ↔
      T.Reach s z ∧ (U (observe z)).Reach (receive (observe z)) r := by
  rw [reach_iff]
  change (Passage.system T (fiber U) id _).Reach (.upstream s)
    (.downstream z ⟨observe z, r⟩) ↔ _
  rw [Passage.reach_downstream_iff]
  simp only [id_eq, fiber_reach_iff]
  constructor
  · rintro ⟨_, hs, _, rfl, hr⟩
    exact ⟨hs, hr⟩
  · rintro ⟨hs, hr⟩
    exact ⟨z, hs, hz, rfl, hr⟩

theorem completed_iff (s z : S) (hz : T.Terminal z) (r : R (observe z)) :
    ((system T U observe receive).Reach (upstream s) (downstream z hz r) ∧
      (system T U observe receive).Terminal (downstream z hz r)) ↔
      T.Reach s z ∧ (U (observe z)).Reach (receive (observe z)) r ∧
        (U (observe z)).Terminal r := by
  rw [reach_downstream_iff, downstream_terminal_iff, and_assoc]

def archive (q : State T observe R) : Option S :=
  match q.1 with
  | .upstream _ => none
  | .downstream sender _ => some sender

private theorem archive_step {p q : State T observe R} {s : S}
    {a : Passage.Label A (Σ o, B o)} (hp : archive p = some s)
    (hs : (system T U observe receive).step p a q) : archive q = some s := by
  rcases p with ⟨p, hp'⟩
  rcases q with ⟨q, hq'⟩
  cases hs with
  | upstream _ => cases hp
  | handoff _ => cases hp
  | downstream _ => exact hp

theorem archive_persistent {p q : State T observe R} {s : S}
    (hp : archive p = some s) (h : (system T U observe receive).Reach p q) :
    archive q = some s := by
  induction h with
  | refl => exact hp
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    exact archive_step ih ha

theorem downstream_eq_iff (s t : S) (hs : T.Terminal s) (ht : T.Terminal t)
    (r : R (observe s)) (u : R (observe t)) :
    downstream s hs r = downstream t ht u ↔
      (⟨s, r⟩ : Σ s, R (observe s)) = ⟨t, u⟩ := by
  constructor
  · intro h
    have heq : s = t := Option.some.inj (congrArg archive h)
    subst t
    have hr : (⟨observe s, r⟩ : Σ o, R o) = ⟨observe s, u⟩ :=
      (Passage.State.downstream.inj (congrArg Subtype.val h)).2
    have hu : r = u := eq_of_heq (Sigma.mk.inj_iff.mp hr).2
    exact hu ▸ rfl
  · intro h
    obtain ⟨hst, hru⟩ := Sigma.mk.inj_iff.mp h
    subst t
    cases eq_of_heq hru
    rfl

def output (observeB : ∀ o, R o → P) (q : State T observe R) : Option (S × P) :=
  match q.1 with
  | .upstream _ => none
  | .downstream sender receiver => some (sender, observeB receiver.1 receiver.2)

theorem mem_outcomes_iff (observeB : ∀ o, R o → P) (s z : S) (b : P) :
    some (z, b) ∈ (system T U observe receive).outcomes (output observeB) (upstream s) ↔
      T.Reach s z ∧ T.Terminal z ∧
        b ∈ (U (observe z)).outcomes (observeB (observe z)) (receive (observe z)) := by
  constructor
  · rintro ⟨⟨q, hq⟩, hr, ht, ho⟩
    cases q with
    | upstream t => exact False.elim (upstream_not_terminal t ht)
    | downstream t receiver =>
      obtain ⟨o, r⟩ := receiver
      have hterm := hq.1
      have hindex : o = observe t := hq.2
      subst o
      obtain ⟨rfl, hb⟩ : t = z ∧ observeB (observe t) r = b := by
        simpa only [output, Option.some.injEq, Prod.mk.injEq] using ho
      obtain ⟨hs, hU⟩ := (reach_downstream_iff s t hterm r).mp hr
      exact ⟨hs, hterm, r, hU, (downstream_terminal_iff t hterm r).mp ht, hb⟩
  · rintro ⟨hs, hterm, r, hr, ht, hb⟩
    exact ⟨downstream z hterm r, (reach_downstream_iff s z hterm r).mpr ⟨hs, hr⟩,
      (downstream_terminal_iff z hterm r).mpr ht,
      congrArg (fun value => some (z, value)) hb⟩

def upstreamFormula : Formula A → Formula (Passage.Label A (Σ o, B o))
  | .tt => .tt
  | .neg φ => .neg (upstreamFormula φ)
  | .and φ ψ => .and (upstreamFormula φ) (upstreamFormula ψ)
  | .dia a φ => .dia (.upstream a) (upstreamFormula φ)

/-- Upstream modalities retain branching distinctions before handoff. -/
theorem upstream_sat_iff (s : S) (φ : Formula A) :
    Sat (system T U observe receive) (upstream s) (upstreamFormula φ) ↔ Sat T s φ := by
  induction φ generalizing s with
  | tt => rfl
  | neg φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | dia a φ ih =>
    constructor
    · rintro ⟨⟨q, hq⟩, hs, hφ⟩
      cases hs with
      | upstream hs => exact ⟨_, hs, (ih _).mp hφ⟩
    · rintro ⟨t, hs, hφ⟩
      exact ⟨upstream t, Passage.Step.upstream hs, (ih t).mpr hφ⟩

end MinervaOrder.Spine.HistoryPassage

/-- info: 'MinervaOrder.Spine.HistoryPassage.fiber_reach_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.fiber_reach_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.fiber_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.fiber_terminal_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.valid_step' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.valid_step

/-- info: 'MinervaOrder.Spine.HistoryPassage.projection' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.projection

/-- info: 'MinervaOrder.Spine.HistoryPassage.path_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.path_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.reach_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.reach_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.upstream_not_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.upstream_not_terminal

/-- info: 'MinervaOrder.Spine.HistoryPassage.downstream_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.downstream_terminal_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.reach_downstream_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.reach_downstream_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.completed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.completed_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.archive_persistent' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.archive_persistent

/-- info: 'MinervaOrder.Spine.HistoryPassage.downstream_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.downstream_eq_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.mem_outcomes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.mem_outcomes_iff

/-- info: 'MinervaOrder.Spine.HistoryPassage.upstream_sat_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.upstream_sat_iff

import MinervaOrder.Spine

/-!
# Accepted passage with a retained sender

Sequential composition of invocation protocols. Only an accepted terminal result
starts the receiver. Rejection remains an upstream terminal state. The complete
sender and its selected payload remain in every downstream state.

Terminality here concerns the caller's protocol, not an underlying token net.
This is mathematical process semantics, not a Rust extraction correspondence.
-/

namespace Minerva.Process.Passage

open MinervaOrder.Spine

variable {S S' A O R R' B : Type*}

inductive State (S O R : Type*)
  | upstream (sender : S)
  | downstream (sender : S) (payload : O) (receiver : R)

inductive Label (A B : Type*)
  | upstream (label : A)
  | handoff
  | downstream (label : B)

inductive Step (T : LTS S A) (U : LTS R B) (accept : S → Option O) (receive : O → R) :
    State S O R → Label A B → State S O R → Prop
  | upstream {s t a} (step : T.step s a t) :
      Step T U accept receive (.upstream s) (.upstream a) (.upstream t)
  | handoff {s o} (terminal : T.Terminal s) (accepted : accept s = some o) :
      Step T U accept receive (.upstream s) .handoff (.downstream s o (receive o))
  | downstream {s o r t b} (step : U.step r b t) :
      Step T U accept receive (.downstream s o r) (.downstream b) (.downstream s o t)

def system (T : LTS S A) (U : LTS R B) (accept : S → Option O) (receive : O → R) :
    LTS (State S O R) (Label A B) := ⟨Step T U accept receive⟩

variable {T : LTS S A} {U : LTS R B} {accept : S → Option O} {receive : O → R}

theorem upstream_terminal_iff (s : S) :
    (system T U accept receive).Terminal (.upstream s) ↔
      T.Terminal s ∧ accept s = none := by
  constructor
  · intro h
    refine ⟨fun a t ht => h _ _ (.upstream ht), ?_⟩
    cases heq : accept s with
    | none => rfl
    | some o => exact False.elim (h _ _ (.handoff (fun a t ht => h _ _ (.upstream ht)) heq))
  · rintro ⟨ht, ha⟩ a q h
    cases h with
    | upstream hs => exact ht _ _ hs
    | handoff _ hs => simp [ha] at hs

theorem downstream_terminal_iff (s : S) (o : O) (r : R) :
    (system T U accept receive).Terminal (.downstream s o r) ↔ U.Terminal r := by
  constructor
  · intro h b t ht
    exact h _ _ (.downstream ht)
  · intro h a t ht
    cases ht with
    | downstream hs => exact h _ _ hs

private theorem reach_upstream {s t : S} (h : T.Reach s t) :
    (system T U accept receive).Reach (.upstream s) (.upstream t) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    exact ih.tail (.upstream ha)

private theorem reach_downstream (s : S) (o : O) {r t : R} (h : U.Reach r t) :
    (system T U accept receive).Reach (.downstream s o r) (.downstream s o t) := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    exact ih.tail (.downstream ha)

private theorem reach_factor {s : S} {q : State S O R}
    (h : (system T U accept receive).Reach (.upstream s) q) :
    match q with
    | .upstream t => T.Reach s t
    | .downstream t o r =>
        T.Reach s t ∧ T.Terminal t ∧ accept t = some o ∧ U.Reach (receive o) r := by
  induction h with
  | refl => exact .refl _ _
  | tail _ hm ih =>
    obtain ⟨a, ha⟩ := hm
    cases ha with
    | upstream hs => exact ih.tail hs
    | handoff ht ha => exact ⟨ih, ht, ha, .refl _ _⟩
    | downstream hs => exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.tail hs⟩

/-- The archived sender is exactly the state that produced the accepted payload. -/
theorem reach_downstream_iff (s t : S) (o : O) (r : R) :
    (system T U accept receive).Reach (.upstream s) (.downstream t o r) ↔
      T.Reach s t ∧ T.Terminal t ∧ accept t = some o ∧ U.Reach (receive o) r := by
  refine ⟨reach_factor, ?_⟩
  rintro ⟨hst, ht, ha, hr⟩
  exact ((reach_upstream hst).tail (.handoff ht ha)).trans (reach_downstream t o hr)

/-- Receiver failure, if represented by its terminal state, retains sender and payload too. -/
theorem downstream_reach_retains {s t : S} {o p : O} {r q : R}
    (h : (system T U accept receive).Reach (.downstream s o r) (.downstream t p q)) :
    s = t ∧ o = p := by
  have invariant : ∀ v, (system T U accept receive).Reach (.downstream s o r) v →
      ∃ z, v = .downstream s o z := by
    intro v hv
    induction hv with
    | refl => exact ⟨r, rfl⟩
    | tail _ hm ih =>
      obtain ⟨z, rfl⟩ := ih
      obtain ⟨a, ha⟩ := hm
      cases ha with
      | downstream hs => exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := invariant _ h
  cases hz
  exact ⟨rfl, rfl⟩

inductive Related (sender : S → S' → Prop) (receiver : O → R → R' → Prop) :
    State S O R → State S' O R' → Prop
  | upstream {s t} (related : sender s t) : Related sender receiver (.upstream s) (.upstream t)
  | downstream {s t o r q} (archived : sender s t) (related : receiver o r q) :
      Related sender receiver (.downstream s o r) (.downstream t o q)

private theorem Related.reverse {RA : S → S' → Prop} {RB : O → R → R' → Prop}
    {p q} (h : Related RA RB p q) :
    Related (fun t s => RA s t) (fun o q r => RB o r q) q p := by
  cases h with
  | upstream h => exact .upstream h
  | downstream ha hb => exact .downstream ha hb

variable {T' : LTS S' A} {U' : LTS R' B} {accept' : S' → Option O} {receive' : O → R'}
  {RA : S → S' → Prop} {RB : O → R → R' → Prop}

private theorem passage_simulation
    (sender : Bisimulation T T' RA)
    (acceptance : ∀ s t, RA s t → T.Terminal s → accept s = accept' t)
    (receiver : ∀ o, Simulation U U' (RB o))
    (initial : ∀ s t o, RA s t → T.Terminal s → accept s = some o →
      RB o (receive o) (receive' o)) :
    Simulation (system T U accept receive) (system T' U' accept' receive') (Related RA RB) := by
  intro p q hr a p' hp
  cases hr with
  | upstream hr =>
    cases hp with
    | upstream hs =>
      obtain ⟨t', ht, hr'⟩ := sender.1 hr hs
      exact ⟨_, .upstream ht, .upstream hr'⟩
    | handoff ht ha =>
      have accepted := (acceptance _ _ hr ht).symm.trans ha
      exact ⟨_, .handoff ((sender.terminal_iff hr).mp ht) accepted,
        .downstream hr (initial _ _ _ hr ht ha)⟩
  | downstream ha hb =>
    cases hp with
    | downstream hs =>
      obtain ⟨q', hq, hr'⟩ := receiver _ hb hs
      exact ⟨_, .downstream hq, .downstream ha hr'⟩

/-- Replacement respects both acceptance and rejection, and retains related sender states. -/
theorem bisimulation
    (sender : Bisimulation T T' RA)
    (acceptance : ∀ s t, RA s t → T.Terminal s → accept s = accept' t)
    (receiver : ∀ o, Bisimulation U U' (RB o))
    (initial : ∀ s t o, RA s t → T.Terminal s → accept s = some o →
      RB o (receive o) (receive' o)) :
    Bisimulation (system T U accept receive) (system T' U' accept' receive') (Related RA RB) := by
  refine ⟨passage_simulation sender acceptance (fun o => (receiver o).1) initial, ?_⟩
  have reverse := passage_simulation sender.flip
    (accept := accept') (accept' := accept) (receive := receive') (receive' := receive)
    (fun t s hr ht => (acceptance s t hr ((sender.terminal_iff hr).mpr ht)).symm)
    (fun o => (receiver o).2)
    (fun t s o hr ht ha => initial s t o hr ((sender.terminal_iff hr).mpr ht)
      ((acceptance s t hr ((sender.terminal_iff hr).mpr ht)).trans ha))
  intro q p hr a q' hq
  obtain ⟨p', hp, hr'⟩ := reverse hr.reverse hq
  exact ⟨p', hp, hr'.reverse⟩

/-- Both phases expose the chosen sender view; receiver observations retain the actual payload. -/
def observe {P Q : Type*} (sender : S → P) (receiver : R → Q) : State S O R → P ⊕ (P × O × Q)
  | .upstream s => .inl (sender s)
  | .downstream s o r => .inr (sender s, o, receiver r)

theorem observations_eq {P Q : Type*} {left : S → P} {right : S' → P}
    {down : R → Q} {down' : R' → Q}
    (sender : ∀ s t, RA s t → left s = right t)
    (receiver : ∀ o r q, RB o r q → down r = down' q)
    {p q} (related : Related RA RB p q) : observe left down p = observe right down' q := by
  cases related with
  | upstream hr => exact congrArg Sum.inl (sender _ _ hr)
  | downstream ha hb => simp only [observe, sender _ _ ha, receiver _ _ _ hb]

end Minerva.Process.Passage

/-- info: 'Minerva.Process.Passage.upstream_terminal_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Passage.upstream_terminal_iff
/-- info: 'Minerva.Process.Passage.downstream_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.downstream_terminal_iff
/-- info: 'Minerva.Process.Passage.reach_downstream_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.reach_downstream_iff
/-- info: 'Minerva.Process.Passage.downstream_reach_retains' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.downstream_reach_retains
/-- info: 'Minerva.Process.Passage.bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Passage.bisimulation
/-- info: 'Minerva.Process.Passage.observations_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Passage.observations_eq

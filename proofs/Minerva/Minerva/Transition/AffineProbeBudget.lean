import Minerva.Transition.TypedExitTesting

set_option autoImplicit false

/-!
# Public probe budgets for signed exit tests

A command's charge is known before it is taken and applies to every possible
row, including source terminals. The public environment governs authority and
the supplied interface gives a total row relation. A one-use coupon model must
represent spent rights in that interface and justify its charge assignment.

Trimming substitutes a passing halt before the first unaffordable command.
It preserves every affordable rejected ending with its exact spend and
bounds all actual paths, including paths from unspecified states. This changes
the client. A supplied client's own budget still ranges over all its runs.
An executable sublanguage needs closure of its admitted clients under trimming.
-/

namespace Minerva.Transition.AffineProbeBudget

open Minerva.Transition.TypedExitTesting

universe i
variable {I : Interface.{i}} {view : I.View} {depth : Nat}

/-- Public command charge. Zero-cost commands can change both state and view. -/
abbrev Charge (I : Interface.{i}) := ⦃view : I.View⦄ → I.Command view → Nat

/-- Ending and spend come from the same actual run. A terminal row pays for
the command before ending; a continuing row hands its exact state to the
single branch chosen by its public response. -/
def Runs (charge : Charge I) : {depth : Nat} → {view : I.View} →
    Client I depth view → I.State view → Ending I.Terminal → Nat → Prop
  | _, _, .halt pass, _, ending, spend => ending = .verdict pass ∧ spend = 0
  | _, _, .act command branch, state, ending, spend =>
    (∃ reason, I.row state command (.inr reason) ∧ ending = .source reason ∧
      spend = charge command) ∨
    (∃ response successor rest, I.row state command (.inl ⟨response, successor⟩) ∧
      Runs charge (branch response) successor ending rest ∧ spend = charge command + rest)

theorem ends_iff_exists_runs (charge : Charge I) (client : Client I depth view)
    (state : I.State view) (ending : Ending I.Terminal) :
    client.Ends state ending ↔ ∃ spend, Runs charge client state ending spend := by
  induction client with
  | halt pass => exact ⟨fun h => ⟨0, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | act command branch ih =>
    constructor
    · rintro (⟨reason, row, rfl⟩ | ⟨response, successor, row, ends⟩)
      · exact ⟨_, Or.inl ⟨reason, row, rfl, rfl⟩⟩
      · obtain ⟨rest, run⟩ := (ih response successor).1 ends
        exact ⟨_, Or.inr ⟨response, successor, rest, row, run, rfl⟩⟩
    · rintro ⟨_, ⟨reason, row, rfl, _⟩ | ⟨response, successor, rest, row, run, _⟩⟩
      · exact Or.inl ⟨reason, row, rfl⟩
      · exact Or.inr ⟨response, successor, row, (ih response successor).2 ⟨rest, run⟩⟩

def Within (charge : Charge I) (client : Client I depth view) (state : I.State view)
    (budget : Nat) : Prop :=
  ∀ ending spend, Runs charge client state ending spend → spend ≤ budget

theorem within_act_iff (charge : Charge I) (command : I.Command view)
    (branch : (r : I.Response command) → Client I depth (I.next r))
    (state : I.State view) (budget : Nat) :
    Within charge (.act command branch) state budget ↔
      charge command ≤ budget ∧ ∀ r successor, I.row state command (.inl ⟨r, successor⟩) →
        Within charge (branch r) successor (budget - charge command) := by
  constructor
  · intro bound
    have affordable : charge command ≤ budget := by
      obtain ⟨ending, ends⟩ := (Client.act command branch).exists_ending state
      obtain ⟨spend, run⟩ := (ends_iff_exists_runs charge _ _ _).1 ends
      have le := bound _ _ run
      rcases run with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> omega
    refine ⟨affordable, ?_⟩
    intro r successor row ending rest child
    have le := bound _ _ (Or.inr ⟨r, successor, rest, row, child, rfl⟩)
    omega
  · rintro ⟨affordable, children⟩ ending spend
    rintro (⟨_, _, _, rfl⟩ | ⟨r, successor, rest, row, child, rfl⟩)
    · exact affordable
    · have le := children r successor row ending rest child
      omega

/-- Preserve the original depth index and every declared continuing case of
an affordable command. An unaffordable command is never issued. -/
def trim (charge : Charge I) (budget : Nat) :
    {depth : Nat} → {view : I.View} → Client I depth view → Client I depth view
  | _, _, .halt pass => .halt pass
  | _, _, .act command branch =>
    if charge command ≤ budget then
      .act command (fun response => trim charge (budget - charge command) (branch response))
    else .halt true

theorem within_trim (charge : Charge I) (budget : Nat) (client : Client I depth view)
    (state : I.State view) : Within charge (trim charge budget client) state budget := by
  induction client generalizing budget with
  | halt pass =>
    simp only [trim]
    rintro _ _ ⟨_, rfl⟩
    exact Nat.zero_le _
  | act command branch ih =>
    simp only [trim]
    split
    · apply (within_act_iff ..).2
      exact ⟨‹_›, fun r s _ => ih r _ s⟩
    · rintro _ _ ⟨_, rfl⟩
      exact Nat.zero_le _

/-- Exact preservation includes the terminal reason and spend. Passing
synthetic halts explain the restriction to rejected endings. -/
theorem runs_trim_rejected_iff (charge : Charge I) (convention : I.Terminal → Bool)
    (budget : Nat) (client : Client I depth view) (state : I.State view)
    (ending : Ending I.Terminal) (spend : Nat) (rejected : ¬ ending.Accepted convention) :
    Runs charge (trim charge budget client) state ending spend ↔
      Runs charge client state ending spend ∧ spend ≤ budget := by
  induction client generalizing budget spend with
  | halt pass =>
    simp only [trim]
    exact ⟨fun h => ⟨h, h.2 ▸ Nat.zero_le _⟩, And.left⟩
  | act command branch ih =>
    simp only [trim]
    split
    next affordable =>
      constructor
      · intro run
        refine ⟨?_, within_trim charge budget (.act command branch) state ending spend ?_⟩
        · rcases run with term | ⟨r, s, rest, row, child, rfl⟩
          · exact Or.inl term
          · exact Or.inr ⟨r, s, rest, row, ((ih r _ s rest).1 child).1, rfl⟩
        · simpa only [trim, if_pos affordable] using run
      · rintro ⟨term | ⟨r, s, rest, row, child, rfl⟩, le⟩
        · exact Or.inl term
        · exact Or.inr ⟨r, s, rest, row, (ih r _ s rest).2 ⟨child, by omega⟩, rfl⟩
    next expensive =>
      constructor
      · rintro ⟨rfl, _⟩
        exact (rejected rfl).elim
      · rintro ⟨⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩, le⟩ <;> omega

def CheapReject (charge : Charge I) (convention : I.Terminal → Bool)
    (client : Client I depth view) (state : I.State view) (budget : Nat) : Prop :=
  ∃ ending spend, Runs charge client state ending spend ∧ ¬ ending.Accepted convention ∧
    spend ≤ budget

def Signed (convention : I.Terminal → Bool) (client : Client I depth view)
    (P N : I.State view → Prop) : Prop :=
  (∀ s, P s → client.MustPass convention s) ∧
  (∀ s, N s → ∃ ending, client.Ends s ending ∧ ¬ ending.Accepted convention)

def WeakSigned (charge : Charge I) (convention : I.Terminal → Bool)
    (client : Client I depth view) (P N : I.State view → Prop) (budget : Nat) : Prop :=
  (∀ s, P s → ¬ CheapReject charge convention client s budget) ∧
  (∀ s, N s → CheapReject charge convention client s budget)

theorem trim_rejects_iff (charge : Charge I) (conv : I.Terminal → Bool) (budget : Nat)
    (client : Client I depth view) (s : I.State view) :
    (∃ ending, (trim charge budget client).Ends s ending ∧ ¬ ending.Accepted conv) ↔
      CheapReject charge conv client s budget := by
  constructor
  · rintro ⟨e, ends, rejected⟩
    obtain ⟨k, run⟩ := (ends_iff_exists_runs charge _ _ _).1 ends
    obtain ⟨orig, le⟩ := (runs_trim_rejected_iff charge conv budget client s e k rejected).1 run
    exact ⟨e, k, orig, rejected, le⟩
  · rintro ⟨e, k, orig, rejected, le⟩
    exact ⟨e, (ends_iff_exists_runs charge _ _ _).2
      ⟨k, (runs_trim_rejected_iff charge conv budget client s e k rejected).2 ⟨orig, le⟩⟩,
      rejected⟩

theorem signed_trim_iff (charge : Charge I) (conv : I.Terminal → Bool) (budget : Nat)
    (client : Client I depth view) (P N : I.State view → Prop) :
    Signed conv (trim charge budget client) P N ↔ WeakSigned charge conv client P N budget := by
  constructor
  · rintro ⟨pos, neg⟩
    refine ⟨?_, fun s hn => (trim_rejects_iff ..).1 (neg s hn)⟩
    intro s hp cheap
    obtain ⟨e, ends, rejected⟩ := (trim_rejects_iff ..).2 cheap
    exact rejected (pos s hp e ends)
  · rintro ⟨pos, neg⟩
    refine ⟨?_, fun s hn => (trim_rejects_iff ..).2 (neg s hn)⟩
    intro s hp e ends
    by_contra rejected
    exact pos s hp ((trim_rejects_iff ..).1 ⟨e, ends, rejected⟩)

/-- A signed client whose spend is bounded on the declared domain `U`. -/
def Feasible (charge : Charge I) (conv : I.Terminal → Bool)
    (P N U : I.State view → Prop) (budget : Nat) : Prop :=
  ∃ (depth : Nat) (client : Client I depth view), Signed conv client P N ∧
    ∀ s, U s → Within charge client s budget

theorem weakSigned_of_bounded (charge : Charge I) (conv : I.Terminal → Bool)
    (client : Client I depth view) (P N : I.State view → Prop) (budget : Nat)
    (signed : Signed conv client P N)
    (bound : ∀ s, N s → Within charge client s budget) : WeakSigned charge conv client P N budget := by
  refine ⟨?_, ?_⟩
  · rintro s hp ⟨e, k, run, rejected, _⟩
    exact rejected (signed.1 s hp e ((ends_iff_exists_runs charge _ _ _).2 ⟨k, run⟩))
  · intro s hn
    obtain ⟨e, ends, rejected⟩ := signed.2 s hn
    obtain ⟨k, run⟩ := (ends_iff_exists_runs charge _ _ _).1 ends
    exact ⟨e, k, run, rejected, bound s hn e k run⟩

/-- Equality of threshold feasibility for one signed query. The charged
domain can include arbitrary unspecified states; only coverage of negatives
is used to extract cheap witnesses from a supplied bounded policy. -/
theorem feasible_iff_exists_weak (charge : Charge I) (conv : I.Terminal → Bool)
    (P N U : I.State view → Prop) (budget : Nat) (covers : ∀ s, N s → U s) :
    Feasible charge conv P N U budget ↔
      ∃ (d : Nat) (c : Client I d view), WeakSigned charge conv c P N budget := by
  constructor
  · rintro ⟨d, c, signed, bound⟩
    exact ⟨d, c, weakSigned_of_bounded charge conv c P N budget signed
      (fun s hn => bound s (covers s hn))⟩
  · rintro ⟨d, c, weak⟩
    exact ⟨d, trim charge budget c, (signed_trim_iff ..).2 weak, fun s _ => within_trim charge budget c s⟩

/-- An external admitted language needs both a passing halt at a cut and the
ability to express the resulting branches, as stated by trim closure. -/
theorem admitted_feasible_iff_exists_weak (charge : Charge I) (conv : I.Terminal → Bool)
    (P N U : I.State view → Prop) (budget : Nat) (covers : ∀ s, N s → U s)
    (admitted : {d : Nat} → Client I d view → Prop)
    (closed : ∀ {d} (c : Client I d view), admitted c → admitted (trim charge budget c)) :
    (∃ (d : Nat) (c : Client I d view), admitted c ∧ Signed conv c P N ∧
      ∀ s, U s → Within charge c s budget) ↔
    ∃ (d : Nat) (c : Client I d view), admitted c ∧ WeakSigned charge conv c P N budget := by
  constructor
  · rintro ⟨d, c, adm, signed, bound⟩
    exact ⟨d, c, adm, weakSigned_of_bounded charge conv c P N budget signed
      (fun s hn => bound s (covers s hn))⟩
  · rintro ⟨d, c, adm, weak⟩
    exact ⟨d, trim charge budget c, closed c adm, (signed_trim_iff ..).2 weak,
      fun s _ => within_trim charge budget c s⟩

/-- All positive successor states forced at one common delivered response. -/
def Post (P : I.State view → Prop) (a : I.Command view) (r : I.Response a)
    (t : I.State (I.next r)) : Prop :=
  ∃ s, P s ∧ I.row s a (.inl ⟨r, t⟩)

/-- A negative state's witness uses one actual rejected terminal or one actual
successor in the requested child set for that row's public response. -/
def Route (conv : I.Terminal → Bool) (a : I.Command view) (s : I.State view)
    (K : (r : I.Response a) → I.State (I.next r) → Prop) : Prop :=
  (∃ reason, I.row s a (.inr reason) ∧ ¬ (Ending.source reason).Accepted conv) ∨
  (∃ r t, I.row s a (.inl ⟨r, t⟩) ∧ K r t)

theorem cheapReject_halt_iff (charge : Charge I) (conv : I.Terminal → Bool)
    (pass : Bool) (s : I.State view) (budget : Nat) :
    CheapReject charge conv (.halt (depth := depth) pass) s budget ↔
      ¬ (Ending.verdict pass).Accepted conv := by
  constructor
  · rintro ⟨e, k, ⟨rfl, rfl⟩, rejected, _⟩
    exact rejected
  · exact fun rejected => ⟨_, 0, ⟨rfl, rfl⟩, rejected, Nat.zero_le _⟩

theorem cheapReject_act_iff (charge : Charge I) (conv : I.Terminal → Bool)
    (a : I.Command view) (branch : (r : I.Response a) → Client I depth (I.next r))
    (s : I.State view) (budget : Nat) :
    CheapReject charge conv (.act a branch) s budget ↔ charge a ≤ budget ∧
      Route conv a s (fun r t => CheapReject charge conv (branch r) t (budget - charge a)) := by
  constructor
  · rintro ⟨e, k, term | ⟨r, t, rest, row, child, rfl⟩, rejected, le⟩
    · obtain ⟨reason, row, rfl, rfl⟩ := term
      exact ⟨le, Or.inl ⟨reason, row, rejected⟩⟩
    · exact ⟨by omega, Or.inr ⟨r, t, row, e, rest, child, rejected, by omega⟩⟩
  · rintro ⟨affordable, ⟨reason, row, rejected⟩ | ⟨r, t, row, e, rest, child, rejected, le⟩⟩
    · exact ⟨_, _, Or.inl ⟨reason, row, rfl, rfl⟩, rejected, affordable⟩
    · exact ⟨_, _, Or.inr ⟨r, t, rest, row, child, rfl⟩, rejected, by omega⟩

/-- A bounded-depth derivation for a signed target. Children always have a
common smaller depth, also for a zero-charge command. Each declared response
has a child, so finite response alphabets give finite branching. The chosen
negative sets cover one actual failing alternative per negative. -/
inductive Derivable (charge : Charge I) (conv : I.Terminal → Bool) :
    {v : I.View} → Nat → Nat → (I.State v → Prop) → (I.State v → Prop) → Prop where
  | halt {v : I.View} {d b : Nat} {P N : I.State v → Prop} (pass : Bool)
      (positive : ∀ s, P s → (Ending.verdict pass).Accepted conv)
      (negative : ∀ s, N s → ¬ (Ending.verdict pass).Accepted conv) :
      Derivable charge conv d b P N
  | act {v : I.View} {d b : Nat} {P N : I.State v → Prop}
      (a : I.Command v) (K : (r : I.Response a) → I.State (I.next r) → Prop)
      (affordable : charge a ≤ b)
      (terminal : ∀ s, P s → ∀ reason, I.row s a (.inr reason) → (Ending.source reason).Accepted conv)
      (route : ∀ s, N s → Route conv a s K)
      (children : ∀ r, Derivable charge conv d (b - charge a) (Post P a r) (K r)) :
      Derivable charge conv (d + 1) b P N

theorem derivable_of_weakSigned (charge : Charge I) (conv : I.Terminal → Bool)
    (client : Client I depth view) (P N : I.State view → Prop) (budget : Nat)
    (weak : WeakSigned charge conv client P N budget) : Derivable charge conv depth budget P N := by
  induction client generalizing budget with
  | halt pass =>
    apply Derivable.halt pass
    · intro s hp
      by_contra rejected
      exact weak.1 s hp ((cheapReject_halt_iff ..).2 rejected)
    · exact fun s hn => (cheapReject_halt_iff ..).1 (weak.2 s hn)
  | act a branch ih =>
    by_cases affordable : charge a ≤ budget
    · let K := fun r t => CheapReject charge conv (branch r) t (budget - charge a)
      apply Derivable.act a K affordable
      · intro s hp reason row
        by_contra rejected
        exact weak.1 s hp ((cheapReject_act_iff ..).2 ⟨affordable, Or.inl ⟨reason, row, rejected⟩⟩)
      · exact fun s hn => ((cheapReject_act_iff ..).1 (weak.2 s hn)).2
      · intro r
        apply ih
        refine ⟨?_, fun _ h => h⟩
        rintro t ⟨s, hp, row⟩ child
        exact weak.1 s hp ((cheapReject_act_iff ..).2 ⟨affordable, Or.inr ⟨r, t, row, child⟩⟩)
    · apply Derivable.halt true (fun _ _ => rfl)
      exact fun s hn => (affordable ((cheapReject_act_iff ..).1 (weak.2 s hn)).1).elim

/-- A derivation synthesizes one shared bounded-depth client. Choice assembles
the family of child witnesses indexed by the declared responses. -/
theorem Derivable.exists_weakSigned (charge : Charge I) (conv : I.Terminal → Bool)
    {P N : I.State view → Prop} {budget : Nat} (win : Derivable charge conv depth budget P N) :
    ∃ c : Client I depth view, WeakSigned charge conv c P N budget := by
  induction win with
  | halt pass positive negative =>
    refine ⟨.halt pass, ?_, ?_⟩
    · exact fun s hp bad => (cheapReject_halt_iff ..).1 bad (positive s hp)
    · exact fun s hn => (cheapReject_halt_iff ..).2 (negative s hn)
  | act a K affordable terminal route children ih =>
    choose branch signs using ih
    refine ⟨.act a branch, ?_, ?_⟩
    · intro s hp bad
      rcases ((cheapReject_act_iff ..).1 bad).2 with ⟨reason, row, rejected⟩ | ⟨r, t, row, child⟩
      · exact rejected (terminal s hp reason row)
      · exact (signs r).1 t ⟨s, hp, row⟩ child
    · intro s hn
      apply (cheapReject_act_iff ..).2
      refine ⟨affordable, ?_⟩
      rcases route s hn with term | ⟨r, t, row, hk⟩
      · exact Or.inl term
      · exact Or.inr ⟨r, t, row, (signs r).2 t hk⟩

theorem feasible_iff_derivable (charge : Charge I) (conv : I.Terminal → Bool)
    (P N U : I.State view → Prop) (budget : Nat) (covers : ∀ s, N s → U s) :
    Feasible charge conv P N U budget ↔ ∃ d, Derivable charge conv d budget P N := by
  rw [feasible_iff_exists_weak charge conv P N U budget covers]
  constructor
  · rintro ⟨d, c, weak⟩
    exact ⟨d, derivable_of_weakSigned charge conv c P N budget weak⟩
  · rintro ⟨d, deriv⟩
    exact ⟨d, deriv.exists_weakSigned charge conv⟩

/-- A losing set excludes both halts at each listed obligation. For every
affordable action and every routing that meets the terminal and negative
conditions, it supplies a listed child. A finite implementation must enumerate
or otherwise certify all these choices against the supplied interface. -/
structure LosingCertificate (charge : Charge I) (conv : I.Terminal → Bool) where
  listed : {v : I.View} → Nat → (I.State v → Prop) → (I.State v → Prop) → Prop
  blocksHalt : ∀ {v b} {P N : I.State v → Prop}, listed b P N → ∀ pass,
    (∀ s, P s → (Ending.verdict pass).Accepted conv) →
    (∀ s, N s → ¬ (Ending.verdict pass).Accepted conv) → False
  blocksAction : ∀ {v b} {P N : I.State v → Prop}, listed b P N →
    ∀ (a : I.Command v) (K : (r : I.Response a) → I.State (I.next r) → Prop),
    charge a ≤ b →
    (∀ s, P s → ∀ reason, I.row s a (.inr reason) → (Ending.source reason).Accepted conv) →
    (∀ s, N s → Route conv a s K) →
    ∃ r, listed (b - charge a) (Post P a r) (K r)

theorem LosingCertificate.not_derivable (charge : Charge I) (conv : I.Terminal → Bool)
    (cert : LosingCertificate charge conv) {P N : I.State view → Prop} {budget : Nat}
    (listed : cert.listed budget P N) : ¬ Derivable charge conv depth budget P N := by
  intro deriv
  induction deriv with
  | halt pass positive negative => exact cert.blocksHalt listed pass positive negative
  | act a K affordable terminal route children ih =>
    obtain ⟨r, losing⟩ := cert.blocksAction listed a K affordable terminal route
    exact ih r losing

theorem LosingCertificate.infeasible (charge : Charge I) (conv : I.Terminal → Bool)
    (cert : LosingCertificate charge conv) {P N U : I.State view → Prop} {budget : Nat}
    (covers : ∀ s, N s → U s) (listed : cert.listed budget P N) :
    ¬ Feasible charge conv P N U budget := by
  intro feasible
  obtain ⟨_, deriv⟩ := (feasible_iff_derivable charge conv P N U budget covers).1 feasible
  exact cert.not_derivable charge conv listed deriv

theorem Derivable.mono_depth (charge : Charge I) (conv : I.Terminal → Bool)
    {P N : I.State view → Prop} {budget more : Nat} (win : Derivable charge conv depth budget P N)
    (le : depth ≤ more) : Derivable charge conv more budget P N := by
  induction win generalizing more with
  | halt pass positive negative => exact .halt pass positive negative
  | act a K affordable terminal route children ih =>
    cases more with
    | zero => omega
    | succ d =>
      exact .act a K affordable terminal route (fun r => ih r (Nat.le_of_succ_le_succ le))

/-- For finite response alphabets, the obligations with no derivation at any
depth form a losing set. Finiteness supplies a uniform maximum of the child
proof depths. The complement is a semantic certificate; its computation is
a separate task. -/
def completeLosingCertificate (charge : Charge I) (conv : I.Terminal → Bool)
    (responses : ∀ {v} (a : I.Command v), Fintype (I.Response a)) :
    LosingCertificate charge conv where
  listed := fun b P N => ¬ ∃ d, Derivable charge conv d b P N
  blocksHalt := fun listed pass pos neg => listed ⟨0, .halt pass pos neg⟩
  blocksAction := by
    intro v b P N listed a K affordable terminal route
    classical
    letI := responses a
    by_contra absent
    have child : ∀ r, ∃ d, Derivable charge conv d (b - charge a) (Post P a r) (K r) := by
      intro r
      by_contra missing
      exact absent ⟨r, missing⟩
    choose d proofs using child
    exact listed ⟨Finset.univ.sup d + 1, .act a K affordable terminal route
      (fun r => (proofs r).mono_depth charge conv (Finset.le_sup (Finset.mem_univ r)))⟩

theorem infeasible_iff_exists_losing (charge : Charge I) (conv : I.Terminal → Bool)
    (responses : ∀ {v} (a : I.Command v), Fintype (I.Response a))
    (P N U : I.State view → Prop) (budget : Nat) (covers : ∀ s, N s → U s) :
    ¬ Feasible charge conv P N U budget ↔
      ∃ cert : LosingCertificate charge conv, cert.listed budget P N := by
  constructor
  · intro infeasible
    exact ⟨completeLosingCertificate charge conv responses,
      fun deriv => infeasible ((feasible_iff_derivable charge conv P N U budget covers).2 deriv)⟩
  · rintro ⟨cert, listed⟩
    exact cert.infeasible charge conv covers listed

theorem Feasible.mono_budget (charge : Charge I) (conv : I.Terminal → Bool)
    {P N U : I.State view → Prop} {b more : Nat} (feasible : Feasible charge conv P N U b)
    (le : b ≤ more) : Feasible charge conv P N U more := by
  obtain ⟨d, c, signed, bound⟩ := feasible
  exact ⟨d, c, signed, fun s h e k run => Nat.le_trans (bound s h e k run) le⟩

/-- One winning client and a losing certificate at the immediately smaller
budget certify an optimum for the same inventory and row table. -/
theorem optimum_of_losing_predecessor (charge : Charge I) (conv : I.Terminal → Bool)
    {P N U : I.State view → Prop} {budget : Nat} (covers : ∀ s, N s → U s)
    (winning : Feasible charge conv P N U budget)
    (lower : budget = 0 ∨ ∃ cert : LosingCertificate charge conv, cert.listed (budget - 1) P N) :
    Feasible charge conv P N U budget ∧ ∀ b, Feasible charge conv P N U b → budget ≤ b := by
  refine ⟨winning, ?_⟩
  intro b feasible
  rcases lower with rfl | ⟨cert, listed⟩
  · exact Nat.zero_le _
  · by_contra smaller
    exact cert.infeasible charge conv covers listed (feasible.mono_budget charge conv (by omega))

end Minerva.Transition.AffineProbeBudget

/-- info: 'Minerva.Transition.AffineProbeBudget.ends_iff_exists_runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.ends_iff_exists_runs

/-- info: 'Minerva.Transition.AffineProbeBudget.within_act_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.within_act_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.within_trim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.within_trim

/-- info: 'Minerva.Transition.AffineProbeBudget.runs_trim_rejected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.runs_trim_rejected_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.trim_rejects_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.trim_rejects_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.signed_trim_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.signed_trim_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.weakSigned_of_bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.weakSigned_of_bounded

/-- info: 'Minerva.Transition.AffineProbeBudget.feasible_iff_exists_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.feasible_iff_exists_weak

/-- info: 'Minerva.Transition.AffineProbeBudget.admitted_feasible_iff_exists_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.admitted_feasible_iff_exists_weak

/-- info: 'Minerva.Transition.AffineProbeBudget.cheapReject_halt_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.cheapReject_halt_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.cheapReject_act_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.cheapReject_act_iff

/-- info: 'Minerva.Transition.AffineProbeBudget.derivable_of_weakSigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.derivable_of_weakSigned

/-- info: 'Minerva.Transition.AffineProbeBudget.Derivable.exists_weakSigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.Derivable.exists_weakSigned

/-- info: 'Minerva.Transition.AffineProbeBudget.feasible_iff_derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.feasible_iff_derivable

/-- info: 'Minerva.Transition.AffineProbeBudget.LosingCertificate.not_derivable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.LosingCertificate.not_derivable

/-- info: 'Minerva.Transition.AffineProbeBudget.LosingCertificate.infeasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.LosingCertificate.infeasible

/-- info: 'Minerva.Transition.AffineProbeBudget.Derivable.mono_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.Derivable.mono_depth

/-- info: 'Minerva.Transition.AffineProbeBudget.infeasible_iff_exists_losing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.infeasible_iff_exists_losing

/-- info: 'Minerva.Transition.AffineProbeBudget.Feasible.mono_budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.Feasible.mono_budget

/-- info: 'Minerva.Transition.AffineProbeBudget.optimum_of_losing_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeBudget.optimum_of_losing_predecessor

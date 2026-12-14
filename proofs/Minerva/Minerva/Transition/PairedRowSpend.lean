import Minerva.Transition.AffineProbeBudget

set_option autoImplicit false

/-!
# All-run budgets with prices on actual rows

A row carries its actual nonnegative charge. Erasing charges gives exactly
the supplied total interface. Concrete states and prices index the analysis.
The client still branches only on the original delivered public response.
A finite depth bound ensures complete endings even with free cycles.
Implementations supply the rows, their resource meaning, and the adequacy of
the concrete state for future behavior.
-/

namespace Minerva.Transition.PairedRowSpend

open Minerva.Transition.TypedExitTesting

universe i u w
variable {I : Interface.{i}} {v : I.View} {d : Nat}

structure Pricing (I : Interface.{i}) where
  priced : {v : I.View} → I.State v → (a : I.Command v) →
    ((Σ r : I.Response a, I.State (I.next r)) ⊕ I.Terminal) → Nat → Prop
  project : ∀ {v} (s : I.State v) (a : I.Command v) o, I.row s a o ↔ ∃ k, priced s a o k

/-- The same actual priced row supplies the successor and the increment. -/
def Runs (p : Pricing I) : {d : Nat} → {v : I.View} →
    Client I d v → I.State v → Ending I.Terminal → Nat → Prop
  | _, _, .halt pass, _, e, k => e = .verdict pass ∧ k = 0
  | _, _, .act a branch, s, e, k =>
    (∃ reason, p.priced s a (.inr reason) k ∧ e = .source reason) ∨
    (∃ r t inc rest, p.priced s a (.inl ⟨r, t⟩) inc ∧ Runs p (branch r) t e rest ∧ k = inc + rest)

theorem ends_iff_exists_runs (p : Pricing I) (c : Client I d v) (s : I.State v)
    (e : Ending I.Terminal) : c.Ends s e ↔ ∃ k, Runs p c s e k := by
  induction c with
  | halt pass => exact ⟨fun h => ⟨0, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  | act a branch ih =>
    constructor
    · rintro (⟨reason, row, rfl⟩ | ⟨r, t, row, ends⟩)
      · obtain ⟨inc, paid⟩ := (p.project _ _ _).1 row
        exact ⟨inc, Or.inl ⟨reason, paid, rfl⟩⟩
      · obtain ⟨inc, paid⟩ := (p.project _ _ _).1 row
        obtain ⟨rest, run⟩ := (ih r t).1 ends
        exact ⟨_, Or.inr ⟨r, t, inc, rest, paid, run, rfl⟩⟩
    · rintro ⟨k, ⟨reason, paid, rfl⟩ | ⟨r, t, inc, rest, paid, run, _⟩⟩
      · exact Or.inl ⟨reason, (p.project _ _ _).2 ⟨k, paid⟩, rfl⟩
      · exact Or.inr ⟨r, t, (p.project _ _ _).2 ⟨inc, paid⟩, (ih r t).2 ⟨rest, run⟩⟩

theorem signed_iff_priced (p : Pricing I) (conv : I.Terminal → Bool) (c : Client I d v)
    (P N : I.State v → Prop) : AffineProbeBudget.Signed conv c P N ↔
    (∀ s, P s → ∀ e k, Runs p c s e k → e.Accepted conv) ∧
    (∀ s, N s → ∃ e k, Runs p c s e k ∧ ¬ e.Accepted conv) := by
  constructor
  · rintro ⟨pos, neg⟩
    refine ⟨fun s hp e k run => pos s hp e ((ends_iff_exists_runs ..).2 ⟨k, run⟩), ?_⟩
    intro s hn
    obtain ⟨e, ends, rejected⟩ := neg s hn
    obtain ⟨k, run⟩ := (ends_iff_exists_runs p _ _ _).1 ends
    exact ⟨e, k, run, rejected⟩
  · rintro ⟨pos, neg⟩
    constructor
    · intro s hp e ends
      obtain ⟨k, run⟩ := (ends_iff_exists_runs p _ _ _).1 ends
      exact pos s hp e k run
    · intro s hn
      obtain ⟨e, k, run, rejected⟩ := neg s hn
      exact ⟨e, (ends_iff_exists_runs ..).2 ⟨k, run⟩, rejected⟩

def uniform (charge : AffineProbeBudget.Charge I) : Pricing I where
  priced s a o k := I.row s a o ∧ k = charge a
  project _ _ _ := ⟨fun row => ⟨_, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

theorem runs_uniform_iff (charge : AffineProbeBudget.Charge I) (c : Client I d v)
    (s : I.State v) (e : Ending I.Terminal) (k : Nat) :
    Runs (uniform charge) c s e k ↔ AffineProbeBudget.Runs charge c s e k := by
  induction c generalizing k with
  | halt pass => rfl
  | act a branch ih =>
    constructor
    · rintro (⟨reason, ⟨row, rfl⟩, rfl⟩ | ⟨r, t, inc, rest, ⟨row, rfl⟩, run, rfl⟩)
      · exact Or.inl ⟨reason, row, rfl, rfl⟩
      · exact Or.inr ⟨r, t, rest, row, (ih r t rest).1 run, rfl⟩
    · rintro (⟨reason, row, rfl, rfl⟩ | ⟨r, t, rest, row, run, rfl⟩)
      · exact Or.inl ⟨reason, ⟨row, rfl⟩, rfl⟩
      · exact Or.inr ⟨r, t, _, rest, ⟨row, rfl⟩, (ih r t rest).2 run, rfl⟩

/-- A public history may contain many possible expenditures at one concrete state. -/
abbrev History (I : Interface.{i}) (v : I.View) := I.State v → Nat → Prop

def initial (U : I.State v → Prop) : History I v := fun s k => U s ∧ k = 0

def advance (p : Pricing I) (H : History I v) (a : I.Command v) (r : I.Response a) :
    History I (I.next r) :=
  fun t total => ∃ s past inc, H s past ∧ p.priced s a (.inl ⟨r, t⟩) inc ∧ total = past + inc

/-- A price determined by the delivered case preserves a common accumulator
on that case. The support still uses the actual paired successors. This
post-delivery calculation does not authorize any alternative before delivery. -/
theorem advance_common_iff (p : Pricing I) (H : History I v) (a : I.Command v)
    (r : I.Response a) (past fee : Nat) (common : ∀ s k, H s k → k = past)
    (casePrice : ∀ s t inc, H s past → p.priced s a (.inl ⟨r, t⟩) inc → inc = fee)
    (t : I.State (I.next r)) (k : Nat) : advance p H a r t k ↔
    k = past + fee ∧ ∃ s, H s past ∧ I.row s a (.inl ⟨r, t⟩) := by
  constructor
  · rintro ⟨s, j, inc, hs, paid, rfl⟩
    obtain rfl := common s j hs
    obtain rfl := casePrice s t inc hs paid
    exact ⟨rfl, s, hs, (p.project _ _ _).2 ⟨_, paid⟩⟩
  · rintro ⟨rfl, s, hs, row⟩
    obtain ⟨inc, paid⟩ := (p.project _ _ _).1 row
    obtain rfl := casePrice s t inc hs paid
    exact ⟨s, past, inc, hs, paid, rfl⟩

def Safe (p : Pricing I) (c : Client I d v) (H : History I v) (budget : Nat) : Prop :=
  ∀ s past, H s past → ∀ e rest, Runs p c s e rest → past + rest ≤ budget

theorem safe_initial_iff (p : Pricing I) (c : Client I d v) (U : I.State v → Prop) (b : Nat) :
    Safe p c (initial U) b ↔ ∀ s, U s → ∀ e k, Runs p c s e k → k ≤ b := by
  constructor
  · exact fun h s hs e k run => Nat.zero_add k ▸ h s 0 ⟨hs, rfl⟩ e k run
  · rintro h s past ⟨hs, rfl⟩ e k run
    simpa only [Nat.zero_add] using h s hs e k run

def TerminalsWithin (p : Pricing I) (H : History I v) (a : I.Command v) (b : Nat) : Prop :=
  ∀ s past, H s past → ∀ reason inc, p.priced s a (.inr reason) inc → past + inc ≤ b

theorem safe_act_iff (p : Pricing I) (H : History I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) (b : Nat) :
    Safe p (.act a branch) H b ↔ TerminalsWithin p H a b ∧
      ∀ r, Safe p (branch r) (advance p H a r) b := by
  constructor
  · intro safe
    refine ⟨fun s past hs reason inc row => safe s past hs _ inc (Or.inl ⟨reason, row, rfl⟩), ?_⟩
    rintro r t total ⟨s, past, inc, hs, row, rfl⟩ e rest run
    have bound := safe s past hs e (inc + rest) (Or.inr ⟨r, t, inc, rest, row, run, rfl⟩)
    exact Nat.add_assoc past inc rest ▸ bound
  · rintro ⟨term, child⟩ s past hs e k (⟨reason, row, _⟩ | ⟨r, t, inc, rest, row, run, rfl⟩)
    · exact term s past hs reason k row
    · exact Nat.add_assoc past inc rest ▸ child r t (past + inc) ⟨s, past, inc, hs, row, rfl⟩ e rest run

/-- Totality ensures even an always-rejecting suffix witnesses its prefix expense. -/
theorem reached_spend_le (p : Pricing I) (c : Client I d v) {H : History I v} {b : Nat}
    (safe : Safe p c H b) {s : I.State v} {k : Nat} (reached : H s k) : k ≤ b := by
  obtain ⟨e, ends⟩ := c.exists_ending s
  obtain ⟨rest, run⟩ := (ends_iff_exists_runs p c s e).1 ends
  exact Nat.le_trans (Nat.le_add_right k rest) (safe s k reached e rest run)

/-- Domination compares past expenditures only at the same complete concrete state. -/
def Dominated (H G : History I v) : Prop :=
  ∀ s k, H s k → ∃ j, G s j ∧ k ≤ j

def Equivalent (H G : History I v) : Prop := Dominated H G ∧ Dominated G H

theorem safe_of_dominated (p : Pricing I) (c : Client I d v) {H G : History I v} {b : Nat}
    (dom : Dominated H G) (safe : Safe p c G b) : Safe p c H b := by
  intro s k hk e rest run
  obtain ⟨j, hj, le⟩ := dom s k hk
  exact Nat.le_trans (Nat.add_le_add_right le rest) (safe s j hj e rest run)

theorem equivalent_safe_iff (p : Pricing I) (c : Client I d v) {H G : History I v} (b : Nat)
    (eqv : Equivalent H G) : Safe p c H b ↔ Safe p c G b :=
  ⟨safe_of_dominated p c eqv.2, safe_of_dominated p c eqv.1⟩

theorem equivalent_reached_iff {H G : History I v} (eqv : Equivalent H G) (s : I.State v) :
    (∃ k, H s k) ↔ ∃ j, G s j := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, hj, _⟩ := eqv.1 s k hk
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    obtain ⟨k, hk, _⟩ := eqv.2 s j hj
    exact ⟨k, hk⟩

theorem dominated_advance (p : Pricing I) {H G : History I v} (dom : Dominated H G)
    (a : I.Command v) (r : I.Response a) : Dominated (advance p H a r) (advance p G a r) := by
  rintro t k ⟨s, past, inc, hs, row, rfl⟩
  obtain ⟨j, hj, le⟩ := dom s past hs
  exact ⟨j + inc, ⟨s, j, inc, hj, row, rfl⟩, Nat.add_le_add_right le inc⟩

theorem equivalent_advance (p : Pricing I) {H G : History I v} (eqv : Equivalent H G)
    (a : I.Command v) (r : I.Response a) : Equivalent (advance p H a r) (advance p G a r) :=
  ⟨dominated_advance p eqv.1 a r, dominated_advance p eqv.2 a r⟩

/-- Each present maximum is attained and bounds its fiber. Empty fibers have no maximum. -/
def FiberMaxima {S : Type u} (reached : S → Nat → Prop) (peak : S → Option Nat) : Prop :=
  (∀ s k, peak s = some k → reached s k) ∧ (∀ s k, reached s k → ∃ j, peak s = some j ∧ k ≤ j)

/-- Attained maximum spend at each concrete state. -/
def Maxima (H : History I v) (peak : I.State v → Option Nat) : Prop :=
  FiberMaxima H peak

theorem maxima_initial (U : I.State v → Prop) [DecidablePred U] :
    Maxima (initial U) (fun s => if U s then some 0 else none) := by
  constructor
  · intro s k eq
    change (if U s then some 0 else none) = some k at eq
    split at eq
    · cases eq
      exact ⟨‹U s›, rfl⟩
    · cases eq
  · rintro s k ⟨hs, rfl⟩
    exact ⟨0, if_pos hs, Nat.le_refl _⟩

theorem maxima_equivalent {H : History I v} {peak : I.State v → Option Nat}
    (maxima : Maxima H peak) : Equivalent H (fun s k => peak s = some k) :=
  ⟨maxima.2, fun s j hj => ⟨j, maxima.1 s j hj, Nat.le_refl j⟩⟩

theorem maxima_safe_iff (p : Pricing I) (c : Client I d v) {H : History I v}
    {peak : I.State v → Option Nat} (b : Nat) (maxima : Maxima H peak) :
    Safe p c H b ↔ Safe p c (fun s k => peak s = some k) b :=
  equivalent_safe_iff p c b (maxima_equivalent maxima)

private def foldMaximum (amounts : Finset Nat) : Option Nat :=
  if h : amounts.Nonempty then some (amounts.max' h) else none

private theorem foldMaximum_maxima {S : Type u} (fiber : S → Finset Nat) :
    FiberMaxima (fun s k => k ∈ fiber s) (fun s => foldMaximum (fiber s)) := by
  constructor
  · intro s k peak
    change foldMaximum (fiber s) = some k at peak
    unfold foldMaximum at peak
    split at peak
    · rename_i nonempty
      cases peak
      exact Finset.max'_mem _ nonempty
    · cases peak
  · intro s k hk
    have nonempty : (fiber s).Nonempty := ⟨k, hk⟩
    exact ⟨_, dif_pos nonempty, Finset.le_max' _ _ hk⟩

/-- Fold a supplied finite fiber of reached expenditures at each concrete state. -/
def finitePeak (fiber : I.State v → Finset Nat) (s : I.State v) : Option Nat :=
  foldMaximum (fiber s)

theorem finitePeak_maxima (fiber : I.State v → Finset Nat) :
    Maxima (I := I) (fun s k => k ∈ fiber s) (finitePeak (I := I) fiber) :=
  foldMaximum_maxima fiber

/-- Budget coverage propagates to every actual continuing row before the
child's verdict, whether its ending is passing or rejecting. -/
theorem continuing_spend_le (p : Pricing I) {H : History I v} {a : I.Command v}
    {branch : (r : I.Response a) → Client I d (I.next r)} {b : Nat}
    (safe : Safe p (.act a branch) H b) {s : I.State v} {past inc : Nat} (hs : H s past)
    {r : I.Response a} {t : I.State (I.next r)} (row : p.priced s a (.inl ⟨r, t⟩) inc) :
    past + inc ≤ b :=
  reached_spend_le p (branch r) (((safe_act_iff ..).1 safe).2 r) ⟨s, past, inc, hs, row, rfl⟩

/-- A signed action checks positive terminals, routes one failure per negative,
and checks cost on the complete posterior at each common child. Signs and past
spends can concern different sets of states. -/
theorem signed_safe_act_iff (p : Pricing I) (conv : I.Terminal → Bool)
    (P N : I.State v → Prop) (H : History I v) (a : I.Command v)
    (branch : (r : I.Response a) → Client I d (I.next r)) (b : Nat) :
    (AffineProbeBudget.Signed conv (.act a branch) P N ∧ Safe p (.act a branch) H b) ↔
    (∀ s, P s → ∀ reason, I.row s a (.inr reason) → conv reason = true) ∧
    TerminalsWithin p H a b ∧
    ∃ K : (r : I.Response a) → I.State (I.next r) → Prop,
      (∀ s, N s → AffineProbeBudget.Route conv a s K) ∧
      ∀ r, AffineProbeBudget.Signed conv (branch r) (AffineProbeBudget.Post P a r) (K r) ∧
        Safe p (branch r) (advance p H a r) b := by
  constructor
  · rintro ⟨⟨pos, neg⟩, safe⟩
    obtain ⟨term, child⟩ := (safe_act_iff ..).1 safe
    let K := fun r (t : I.State (I.next r)) => ∃ e, (branch r).Ends t e ∧ ¬ e.Accepted conv
    refine ⟨fun s hp => ((Client.mustPass_act_iff ..).1 (pos s hp)).1, term, K, ?_, ?_⟩
    · intro s hn
      obtain ⟨e, ends, rejected⟩ := neg s hn
      rcases ends with ⟨reason, row, rfl⟩ | ⟨r, t, row, tail⟩
      · exact Or.inl ⟨reason, row, rejected⟩
      · exact Or.inr ⟨r, t, row, e, tail, rejected⟩
    · intro r
      refine ⟨⟨?_, fun _ neg => neg⟩, child r⟩
      rintro t ⟨s, hp, row⟩
      exact ((Client.mustPass_act_iff ..).1 (pos s hp)).2 r t row
  · rintro ⟨posTerm, term, K, routed, child⟩
    refine ⟨⟨?_, ?_⟩, (safe_act_iff ..).2 ⟨term, fun r => (child r).2⟩⟩
    · intro s hp
      apply (Client.mustPass_act_iff ..).2
      exact ⟨posTerm s hp, fun r t row => (child r).1.1 t ⟨s, hp, row⟩⟩
    · intro s hn
      rcases routed s hn with ⟨reason, row, rejected⟩ | ⟨r, t, row, hk⟩
      · exact ⟨_, Or.inl ⟨reason, row, rfl⟩, rejected⟩
      · obtain ⟨e, tail, rejected⟩ := (child r).1.2 t hk
        exact ⟨e, Or.inr ⟨r, t, row, tail⟩, rejected⟩

/-- Candidate totals at a target, using only its incoming priced rows and
the single largest reached amount at each predecessor. -/
def stepAmounts {S T : Type i} [Fintype S] (peak : S → Option Nat) (fees : S → T → Finset Nat)
    (t : T) : Finset Nat :=
  Finset.univ.biUnion fun s => match peak s with
    | none => ∅
    | some k => (fees s t).image (k + ·)

private theorem mem_stepAmounts {S T : Type i} [Fintype S] (peak : S → Option Nat)
    (fees : S → T → Finset Nat) (t : T) (k : Nat) :
    k ∈ stepAmounts peak fees t ↔ ∃ s past inc, peak s = some past ∧ inc ∈ fees s t ∧ k = past + inc := by
  simp only [stepAmounts, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, h⟩
    cases eq : peak s with
    | none => simp [eq] at h
    | some past =>
      rw [eq] at h
      obtain ⟨inc, hi, sum⟩ := Finset.mem_image.mp h
      exact ⟨s, past, inc, eq, hi, sum.symm⟩
  · rintro ⟨s, past, inc, eq, hi, rfl⟩
    refine ⟨s, ?_⟩
    rw [eq]
    exact Finset.mem_image.mpr ⟨inc, hi, rfl⟩

/-- Per-state maxima propagate by a finite fold using the actual costs for
each source, delivered case and successor. A missing target yields none. -/
theorem maxima_advance_finite (p : Pricing I) [Fintype (I.State v)] {H : History I v}
    {peak : I.State v → Option Nat} (maxima : Maxima H peak) (a : I.Command v) (r : I.Response a)
    (fees : I.State v → I.State (I.next r) → Finset Nat)
    (actual : ∀ s t inc, inc ∈ fees s t ↔ p.priced s a (.inl ⟨r, t⟩) inc) :
    Maxima (advance p H a r) (finitePeak (I := I) (stepAmounts peak fees)) := by
  have folded := finitePeak_maxima (I := I) (v := I.next r) (stepAmounts peak fees)
  constructor
  · intro t k present
    obtain ⟨s, past, inc, prev, hi, sum⟩ := (mem_stepAmounts ..).1 (folded.1 t k present)
    exact ⟨s, past, inc, maxima.1 s past prev, (actual s t inc).1 hi, sum⟩
  · rintro t k ⟨s, past, inc, reached, row, rfl⟩
    obtain ⟨j, prev, le⟩ := maxima.2 s past reached
    have candidate := (mem_stepAmounts peak fees t (j + inc)).2 ⟨s, j, inc, prev, (actual ..).2 row, rfl⟩
    obtain ⟨m, maximum, bound⟩ := folded.2 t (j + inc) candidate
    exact ⟨m, maximum, Nat.le_trans (Nat.add_le_add_right le inc) bound⟩

/-- Collect the amounts realized by any representative of a class. -/
def projectFiber {S : Type u} {C : Type w} (classify : S → C) (reached : S → Nat → Prop) :
    C → Nat → Prop :=
  fun c k => ∃ s, classify s = c ∧ reached s k

/-- For this reply, every representative of a source class has the same
attained maximum fee for each target class. A missing fee means the
representative has no row to that target class for the reply. -/
def ClassFeeMaxima {C D : Type u} (p : Pricing I) (a : I.Command v) (r : I.Response a)
    (sourceClass : I.State v → C) (targetClass : I.State (I.next r) → D)
    (fees : C → D → Option Nat) : Prop :=
  ∀ s, FiberMaxima (projectFiber targetClass (fun t inc => p.priced s a (.inl ⟨r, t⟩) inc))
    (fees (sourceClass s))

/-- Fold the present sums of a source class peak and its fee into each target class. -/
def advanceClassMaxima {C D : Type u} [Fintype C] (peak : C → Option Nat)
    (fees : C → D → Option Nat) (t : D) : Option Nat :=
  foldMaximum (stepAmounts peak (fun c d => (fees c d).elim ∅ (fun fee => {fee})) t)

private theorem mem_optionalFee (fee : Option Nat) (k : Nat) :
    k ∈ fee.elim (∅ : Finset Nat) (fun inc => {inc}) ↔ fee = some k := by
  cases fee <;> simp [eq_comm]

/-- The folded peaks are the attained maxima of the projected concrete step.
The source that attains a class peak supplies a row attaining its class fee. -/
theorem classMaxima_advance {C D : Type u} [Fintype C] (p : Pricing I) (a : I.Command v)
    (r : I.Response a) (sourceClass : I.State v → C) (targetClass : I.State (I.next r) → D)
    {H : History I v} {peak : C → Option Nat} {fees : C → D → Option Nat}
    (maxima : FiberMaxima (projectFiber sourceClass H) peak)
    (actual : ClassFeeMaxima p a r sourceClass targetClass fees) :
    FiberMaxima (projectFiber targetClass (advance p H a r)) (advanceClassMaxima peak fees) := by
  let amounts := stepAmounts peak fun c d => (fees c d).elim ∅ (fun fee => {fee})
  have folded := foldMaximum_maxima amounts
  have candidate (t : D) (k : Nat) : k ∈ amounts t ↔
      ∃ c past inc, peak c = some past ∧ fees c t = some inc ∧ k = past + inc := by
    exact (mem_stepAmounts ..).trans (by simp only [mem_optionalFee])
  constructor
  · intro d k present
    obtain ⟨c, past, inc, hpeak, hfee, sum⟩ := (candidate d k).1 (folded.1 d k present)
    obtain ⟨s, hs, reached⟩ := maxima.1 c past hpeak
    obtain ⟨t, ht, paid⟩ := (actual s).1 d inc (by simpa only [hs] using hfee)
    exact ⟨t, ht, s, past, inc, reached, paid, sum⟩
  · rintro d k ⟨t, ht, s, past, inc, reached, paid, rfl⟩
    obtain ⟨j, hpeak, hpast⟩ := maxima.2 (sourceClass s) past ⟨s, rfl, reached⟩
    obtain ⟨fee, hfee, hinc⟩ := (actual s).2 d inc ⟨t, ht, paid⟩
    have sum := (candidate d (j + fee)).2 ⟨sourceClass s, j, fee, hpeak, hfee, rfl⟩
    obtain ⟨m, maximum, bound⟩ := folded.2 d (j + fee) sum
    exact ⟨m, maximum, Nat.le_trans (Nat.add_le_add hpast hinc) bound⟩

private theorem fiberMaxima_unique {S : Type u} {reached : S → Nat → Prop}
    {first second : S → Option Nat} (left : FiberMaxima reached first)
    (right : FiberMaxima reached second) : first = second := by
  funext s
  cases h : first s with
  | none =>
    cases h' : second s with
    | none => rfl
    | some k =>
      obtain ⟨_, hit, _⟩ := left.2 s k (right.1 s k h')
      simp [h] at hit
  | some k =>
    obtain ⟨j, h', le⟩ := right.2 s k (left.1 s k h)
    obtain ⟨l, hit, le'⟩ := left.2 s j (right.1 s j h')
    rw [h] at hit
    cases hit
    rw [h', Nat.le_antisymm le le']

/-- Updating the projected peaks gives the same map as projecting the step
and taking its attained peaks. -/
theorem classMaxima_advance_eq {C D : Type u} [Fintype C] (p : Pricing I) (a : I.Command v)
    (r : I.Response a) (sourceClass : I.State v → C) (targetClass : I.State (I.next r) → D)
    {H : History I v} {peak : C → Option Nat} {fees : C → D → Option Nat} {nextPeak : D → Option Nat}
    (maxima : FiberMaxima (projectFiber sourceClass H) peak)
    (actual : ClassFeeMaxima p a r sourceClass targetClass fees)
    (next : FiberMaxima (projectFiber targetClass (advance p H a r)) nextPeak) :
    advanceClassMaxima peak fees = nextPeak :=
  fiberMaxima_unique (classMaxima_advance p a r sourceClass targetClass maxima actual) next

end Minerva.Transition.PairedRowSpend

/-- info: 'Minerva.Transition.PairedRowSpend.ends_iff_exists_runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.ends_iff_exists_runs

/-- info: 'Minerva.Transition.PairedRowSpend.signed_iff_priced' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.signed_iff_priced

/-- info: 'Minerva.Transition.PairedRowSpend.runs_uniform_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.runs_uniform_iff

/-- info: 'Minerva.Transition.PairedRowSpend.advance_common_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.advance_common_iff

/-- info: 'Minerva.Transition.PairedRowSpend.safe_initial_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.safe_initial_iff

/-- info: 'Minerva.Transition.PairedRowSpend.safe_act_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.safe_act_iff

/-- info: 'Minerva.Transition.PairedRowSpend.reached_spend_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.reached_spend_le

/-- info: 'Minerva.Transition.PairedRowSpend.safe_of_dominated' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.safe_of_dominated

/-- info: 'Minerva.Transition.PairedRowSpend.equivalent_safe_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.equivalent_safe_iff

/-- info: 'Minerva.Transition.PairedRowSpend.equivalent_reached_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.equivalent_reached_iff

/-- info: 'Minerva.Transition.PairedRowSpend.dominated_advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.dominated_advance

/-- info: 'Minerva.Transition.PairedRowSpend.equivalent_advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.equivalent_advance

/-- info: 'Minerva.Transition.PairedRowSpend.maxima_initial' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.maxima_initial

/-- info: 'Minerva.Transition.PairedRowSpend.maxima_equivalent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.maxima_equivalent

/-- info: 'Minerva.Transition.PairedRowSpend.maxima_safe_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.maxima_safe_iff

/-- info: 'Minerva.Transition.PairedRowSpend.finitePeak_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.finitePeak_maxima

/-- info: 'Minerva.Transition.PairedRowSpend.continuing_spend_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.continuing_spend_le

/-- info: 'Minerva.Transition.PairedRowSpend.signed_safe_act_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.signed_safe_act_iff

/-- info: 'Minerva.Transition.PairedRowSpend.maxima_advance_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.maxima_advance_finite

/-- info: 'Minerva.Transition.PairedRowSpend.FiberMaxima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.FiberMaxima

/-- info: 'Minerva.Transition.PairedRowSpend.projectFiber' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.projectFiber

/-- info: 'Minerva.Transition.PairedRowSpend.ClassFeeMaxima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.ClassFeeMaxima

/-- info: 'Minerva.Transition.PairedRowSpend.advanceClassMaxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.advanceClassMaxima

/-- info: 'Minerva.Transition.PairedRowSpend.classMaxima_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.classMaxima_advance

/-- info: 'Minerva.Transition.PairedRowSpend.classMaxima_advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowSpend.classMaxima_advance_eq

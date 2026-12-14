import MinervaOrder.NormalForm

/-!
# Bounded normal-form search

The roster determines execution order. Fuel bounds changing actions, and a
potential proves that the resulting trace reaches a terminal state. Checking
the resulting total label is complete for confluence under that premise.
-/

namespace MinervaOrder.FairClosure.NormalForm

variable {ι α : Type*} [DecidableEq α]

/-- First changing action in the supplied order, with no scheduling stutters. -/
def next (U : ι → α → α) (actions : List ι) (s : α) : Option ι :=
  actions.find? fun i => decide (U i s ≠ s)

theorem next_changes {U : ι → α → α} {actions : List ι} {s : α} {i : ι}
    (hi : next U actions s = some i) : U i s ≠ s := by
  simpa only [decide_eq_true_eq] using
    (List.find?_some (p := fun j => decide (U j s ≠ s)) hi)

theorem next_none_iff {U : ι → α → α} {actions : List ι} (ha : Covers actions) (s : α) :
    next U actions s = none ↔ CommonFixed U s := by
  simp only [next, List.find?_eq_none, decide_eq_true_eq, not_not]
  exact ⟨fun h i => h i (ha i), fun h i _ => h i⟩

/-- Explicit trace; exhausted fuel carries no terminality claim. -/
def normalizeWord (U : ι → α → α) (actions : List ι) : ℕ → α → List ι
  | 0, _ => []
  | fuel + 1, s => match next U actions s with
    | none => []
    | some i => i :: normalizeWord U actions fuel (U i s)

/-- Endpoint of the bounded trace; terminality requires the potential theorem. -/
def normalize (U : ι → α → α) (actions : List ι) (fuel : ℕ) (s : α) : α :=
  stepWord U (normalizeWord U actions fuel s) s

theorem normalizeWord_length (U : ι → α → α) (actions : List ι) (fuel : ℕ) (s : α) :
    (normalizeWord U actions fuel s).length ≤ fuel := by
  induction fuel generalizing s with
  | zero => simp [normalizeWord]
  | succ fuel ih =>
    simp only [normalizeWord]
    split
    · simp
    · simpa using Nat.succ_le_succ (ih _)

theorem normalize_reachable (U : ι → α → α) (actions : List ι) (fuel : ℕ) (s : α) :
    Reachable U s (normalize U actions fuel s) := ⟨_, rfl⟩

theorem normalize_fixed_input {U : ι → α → α} {actions : List ι} (ha : Covers actions)
    (fuel : ℕ) {s : α} (hs : CommonFixed U s) : normalize U actions fuel s = s := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [normalize, normalizeWord, (next_none_iff ha s).mpr hs]

/-- Remaining potential bounds suffice on every state of the exact reachable cone. -/
theorem normalize_commonFixed {U : ι → α → α} {actions : List ι} (ha : Covers actions)
    {s : α} {μ : α → ℕ} {M : ℕ} (hp : IsPotential U s μ M)
    (fuel : ℕ) {x : α} (hx : Reachable U s x) (hf : M ≤ μ x + fuel) :
    CommonFixed U (normalize U actions fuel x) := by
  induction fuel generalizing x with
  | zero =>
    change CommonFixed U x
    intro i
    by_contra hne
    have hlt := hp.strict x hx i hne
    have hbound := hp.bound (U i x) (hx.step i)
    omega
  | succ fuel ih =>
    unfold normalize normalizeWord
    split
    next hn => exact (next_none_iff ha x).mp hn
    next i hi =>
      change CommonFixed U (normalize U actions fuel (U i x))
      have hlt := hp.strict x hx i (next_changes hi)
      exact ih (hx.step i) (by omega)

/-- Confluent programs have exactly the canonical label, independent of the roster order. -/
theorem canonical_certificate {U : ι → α → α} {actions : List ι} (ha : Covers actions)
    {μ : α → ℕ} {M : ℕ} (hp : ∀ s, IsPotential U s μ M)
    (hc : ConfluentOn U (fun _ => True)) : Certificate U (normalize U actions M) where
  fixed _ hs := normalize_fixed_input ha M hs
  action i s := by
    have hleft := normalize_commonFixed ha (hp s) M (Reachable.refl U s) (by omega)
    have hright := normalize_commonFixed ha (hp s) M ((Reachable.refl U s).step i) (by omega)
    obtain ⟨z, hl, hr⟩ := hc s trivial _ _
      (reduces_stepWord U (normalizeWord U actions M s) s)
      (reduces_stepWord U (i :: normalizeWord U actions M (U i s)) s)
    exact (hright.reduces_eq hr).symm.trans (hleft.reduces_eq hl)

/-- Reachable invariant labels suffice for joinability, even without termination. -/
theorem confluent_of_canonical_certificate {U : ι → α → α} {actions : List ι}
    {M : ℕ}
    (cert : Certificate U (normalize U actions M)) : ConfluentOn U (fun _ => True) := by
  intro s _ x y hx hy
  have hxl := cert.reachable_invariant (hx.reachable (Reachable.refl U s))
  have hyl := cert.reachable_invariant (hy.reachable (Reachable.refl U s))
  refine ⟨normalize U actions M s, ?_, ?_⟩
  · have hr : Reduces U x (normalize U actions M x) :=
      reduces_stepWord U (normalizeWord U actions M x) x
    simpa only [hxl] using hr
  · have hr : Reduces U y (normalize U actions M y) :=
      reduces_stepWord U (normalizeWord U actions M y) y
    simpa only [hyl] using hr

theorem canonical_check_iff [Fintype α] [Fintype ι] {U : ι → α → α}
    {actions : List ι} (ha : Covers actions) {μ : α → ℕ} {M : ℕ}
    (hp : ∀ s, IsPotential U s μ M) :
    check U (normalize U actions M) = true ↔ ConfluentOn U (fun _ => True) := by
  rw [check_iff]
  exact ⟨confluent_of_canonical_certificate, canonical_certificate ha hp⟩

/-- Every valid total label agrees with normalization at every seed. -/
theorem canonical_eq_of_certificate {U : ι → α → α} {actions : List ι}
    (ha : Covers actions) {μ : α → ℕ} {M : ℕ} (hp : ∀ s, IsPotential U s μ M)
    {label : α → α} (cert : Certificate U label) : normalize U actions M = label := by
  funext s
  exact cert.terminal_eq (normalize_reachable U actions M s)
    (normalize_commonFixed ha (hp s) M (Reachable.refl U s) (by omega))

/-- Replay derives both endpoints from the same supplied seed. -/
structure ForkWords (ι : Type*) where
  left : List ι
  right : List ι
  deriving DecidableEq

namespace ForkWords

def Valid (w : ForkWords ι) (U : ι → α → α) (s : α) : Prop :=
  CommonFixed U (stepWord U w.left s) ∧ CommonFixed U (stepWord U w.right s) ∧
    stepWord U w.left s ≠ stepWord U w.right s

instance [Fintype ι] (w : ForkWords ι) (U : ι → α → α) (s : α) : Decidable (w.Valid U s) :=
  inferInstanceAs (Decidable (CommonFixed U (stepWord U w.left s) ∧
    CommonFixed U (stepWord U w.right s) ∧ stepWord U w.left s ≠ stepWord U w.right s))

/-- Candidate rejection makes no claim about confluence. -/
def check [Fintype ι] (w : ForkWords ι) (U : ι → α → α) (s : α) : Bool :=
  decide (w.Valid U s)

theorem check_iff [Fintype ι] (w : ForkWords ι) (U : ι → α → α) (s : α) :
    w.check U s = true ↔ w.Valid U s := by simp [check]

omit [DecidableEq α] in
theorem not_confluent {w : ForkWords ι} {U : ι → α → α} {s : α} (hw : w.Valid U s) :
    ¬ConfluentOn U (Reachable U s) := by
  intro hc
  obtain ⟨z, hl, hr⟩ := hc s (Reachable.refl U s) _ _
    (reduces_stepWord U w.left s) (reduces_stepWord U w.right s)
  exact hw.2.2 ((hw.1.reduces_eq hl).symm.trans (hw.2.1.reduces_eq hr))

end ForkWords

/-- Unchecked traces from a failed label equality; the replay checker validates terminality. -/
def forkAt (U : ι → α → α) (actions : List ι) (fuel : ℕ) (s : α) (i : ι) : ForkWords ι :=
  ⟨normalizeWord U actions fuel s, i :: normalizeWord U actions fuel (U i s)⟩

theorem forkAt_valid {U : ι → α → α} {actions : List ι} (ha : Covers actions)
    {s : α} {i : ι} {μ : α → ℕ} {M : ℕ} (hp : IsPotential U s μ M)
    (hne : normalize U actions M (U i s) ≠ normalize U actions M s) :
    (forkAt U actions M s i).Valid U s := by
  refine ⟨normalize_commonFixed ha hp M (Reachable.refl U s) (by omega),
    normalize_commonFixed ha hp M ((Reachable.refl U s).step i) (by omega), ?_⟩
  exact Ne.symm hne

theorem forkAt_length (U : ι → α → α) (actions : List ι) (fuel : ℕ) (s : α) (i : ι) :
    (forkAt U actions fuel s i).left.length ≤ fuel ∧
      (forkAt U actions fuel s i).right.length ≤ fuel + 1 :=
  ⟨normalizeWord_length U actions fuel s,
    Nat.succ_le_succ (normalizeWord_length U actions fuel (U i s))⟩

/-- Enumeration order fixes which failed local obligation is returned. -/
def disagreement (U : ι → α → α) (states : List α) (actions : List ι) (fuel : ℕ) :
    Option (α × ι) :=
  (states.flatMap fun s => actions.map fun i => (s, i)).find? fun (s, i) =>
    decide (normalize U actions fuel (U i s) ≠ normalize U actions fuel s)

theorem disagreement_some {U : ι → α → α} {states : List α} {actions : List ι}
    {fuel : ℕ} {s : α} {i : ι} (hr : disagreement U states actions fuel = some (s, i)) :
    normalize U actions fuel (U i s) ≠ normalize U actions fuel s := by
  simpa only [decide_eq_true_eq] using
    (List.find?_some (p := fun si : α × ι =>
      decide (normalize U actions fuel (U si.2 si.1) ≠ normalize U actions fuel si.1)) hr)

theorem disagreement_none_iff {U : ι → α → α} {states : List α} {actions : List ι}
    (hs : ∀ s, s ∈ states) (ha : Covers actions) (fuel : ℕ) :
    disagreement U states actions fuel = none ↔
      ∀ i s, normalize U actions fuel (U i s) = normalize U actions fuel s := by
  simp only [disagreement, List.find?_eq_none, decide_eq_true_eq, not_not]
  constructor
  · intro h i s
    exact h (s, i) (List.mem_flatMap.mpr ⟨s, hs s, List.mem_map.mpr ⟨i, ha i, rfl⟩⟩)
  · intro h si _
    exact h si.2 si.1

/-- Absence needs complete state and action rosters and a potential to establish confluence. -/
def search (U : ι → α → α) (states : List α) (actions : List ι) (fuel : ℕ) :
    Option (α × ForkWords ι) :=
  (disagreement U states actions fuel).map fun (s, i) => (s, forkAt U actions fuel s i)

theorem search_sound {U : ι → α → α} {states : List α} {actions : List ι}
    (ha : Covers actions) {μ : α → ℕ} {M : ℕ} (hp : ∀ s, IsPotential U s μ M)
    {s : α} {w : ForkWords ι} (hr : search U states actions M = some (s, w)) : w.Valid U s := by
  unfold search at hr
  cases hd : disagreement U states actions M with
  | none => simp [hd] at hr
  | some si =>
    have heq : (si.1, forkAt U actions M si.1 si.2) = (s, w) := by simpa [hd] using hr
    cases heq
    exact forkAt_valid ha (hp _) (disagreement_some hd)

theorem search_none_iff {U : ι → α → α} {states : List α} {actions : List ι}
    (hs : ∀ s, s ∈ states) (ha : Covers actions) {μ : α → ℕ} {M : ℕ}
    (hp : ∀ s, IsPotential U s μ M) :
    search U states actions M = none ↔ ConfluentOn U (fun _ => True) := by
  simp only [search, Option.map_eq_none_iff, disagreement_none_iff hs ha]
  constructor
  · intro h
    exact confluent_of_canonical_certificate
      ⟨fun _ hf => normalize_fixed_input ha M hf, h⟩
  · intro hc
    exact (canonical_certificate ha hp hc).action

end MinervaOrder.FairClosure.NormalForm

/-- info: 'MinervaOrder.FairClosure.NormalForm.next_changes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.next_changes

/-- info: 'MinervaOrder.FairClosure.NormalForm.next_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.next_none_iff

/-- info: 'MinervaOrder.FairClosure.NormalForm.normalizeWord_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.normalizeWord_length

/-- info: 'MinervaOrder.FairClosure.NormalForm.normalize_reachable' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.normalize_reachable

/-- info: 'MinervaOrder.FairClosure.NormalForm.normalize_fixed_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.normalize_fixed_input

/-- info: 'MinervaOrder.FairClosure.NormalForm.normalize_commonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.normalize_commonFixed

/-- info: 'MinervaOrder.FairClosure.NormalForm.canonical_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.canonical_certificate

/-- info: 'MinervaOrder.FairClosure.NormalForm.confluent_of_canonical_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.confluent_of_canonical_certificate

/-- info: 'MinervaOrder.FairClosure.NormalForm.canonical_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.canonical_check_iff

/-- info: 'MinervaOrder.FairClosure.NormalForm.canonical_eq_of_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.canonical_eq_of_certificate

/-- info: 'MinervaOrder.FairClosure.NormalForm.ForkWords.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.ForkWords.check_iff

/-- info: 'MinervaOrder.FairClosure.NormalForm.ForkWords.not_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.ForkWords.not_confluent

/-- info: 'MinervaOrder.FairClosure.NormalForm.forkAt_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.forkAt_valid

/-- info: 'MinervaOrder.FairClosure.NormalForm.forkAt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.forkAt_length

/-- info: 'MinervaOrder.FairClosure.NormalForm.disagreement_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.disagreement_some

/-- info: 'MinervaOrder.FairClosure.NormalForm.disagreement_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.disagreement_none_iff

/-- info: 'MinervaOrder.FairClosure.NormalForm.search_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.search_sound

/-- info: 'MinervaOrder.FairClosure.NormalForm.search_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.search_none_iff

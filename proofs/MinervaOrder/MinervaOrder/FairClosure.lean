import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MinervaOrder.EvidenceClosure
import MinervaOrder.MedianFamily

/-!
# Finite fair closure (S824 intake)

The question. Three iterations in this lane converge to one endpoint
whatever the order of local steps: the Horn forward closure, the floor
round from a seed, and the join over a roster. Each was proved in its
own vocabulary. This module states the one theorem they instantiate,
with its exact conditions, and the finite counterparts of the
synchronization results the report examined.

The model. A finite station set `ι` and an ordered global state `α`
carrying a bounded potential on the reachable cone; a finite carrier is
one way to obtain that potential, the unit count of a closed floor is
another. Each station owns a lifted action `U i : α → α`. A schedule is a
word over stations or an infinite sequence; firing applies the named
actions in order. A schedule is fair when every station recurs. A
coverage round is a factor of the word in which every station fires.
Rounds are the only clock.

What the module owns:

* termination: with a potential every fair run stabilizes at a common
  fixed point (`IsPotential.fair_stabilizes`);
* the exact least-closure condition: common-fixed-point barrier
  preservation is equivalent to every fair run reaching the least
  common fixed point above the seed (`cfpb_iff_leastClosure`), and
  monotone inflationary actions satisfy it (`leastClosure_of_monotone`);
* the exact determinacy condition: with inflationary actions,
  schedule independence of the endpoint is local confluence of the
  strict step relation on the seed's reachable cone, by termination
  and Newman's lemma (`determinate_iff_localConfluent`);
* potentials: a strictly increasing bounded potential bounds the
  number of nonterminal coverage rounds
  (`IsPotential.fixed_of_factorization`); coordinate rank sums supply
  the strictness half on products (`coordPotential_strictMono`), and a
  bound on the reachable cone is a separate premise; the local family
  of a coordinatewise map has the same fixed points as the map
  (`commonFixed_localOf_iff`), so a synchronous round and its chaotic
  interleaving share one endpoint (`local_endpoint_eq_sync`);
* join exchange: the fair endpoint is the ancestor join
  (`joinExchange_endpoint`), all-seed agreement is exactly strong
  connectivity (`agree_iff_stronglyConnected`), and a strongly
  connected exchange agrees within diameter many coverage rounds
  (`joinExchange_diagonal_of_diameter`);
* heterogeneous operators: agreement for every seed is exactly the
  diagonality of every common fixed point (`allSeeds_diagonal_iff`);
* exhibits decided at carrier size: a determinate noncommuting pair
  with no local swap, a monotone noninflationary cycle, a monotone copy
  divergence, a heterogeneous connected disagreement, and a uniform
  join step that raises the width of the local states from two to
  three.

Non-claims. No raw-firing bound follows from fairness; the identity
station beside an incrementer attains any raw length with `h` rounds
(`raw_delay`). No stopping rule, no lattice-agreement decision, no
stale-read model, and no timing enters. Width is not an order
parameter. The three instances are stated in this module over the
generic kernel; the shipped `Stability` watermark is a readout and is
an instance only over a frozen episode.
-/

namespace MinervaOrder.FairClosure

universe u v

variable {ι : Type u} {α : Type v}

/-! ## Words, runs, and fairness -/

/-- Fire a finite word of stations from `x`, left to right. -/
def stepWord (U : ι → α → α) : List ι → α → α
  | [], x => x
  | i :: w, x => stepWord U w (U i x)

@[simp] theorem stepWord_nil (U : ι → α → α) (x : α) : stepWord U [] x = x := rfl

@[simp] theorem stepWord_cons (U : ι → α → α) (i : ι) (w : List ι) (x : α) :
    stepWord U (i :: w) x = stepWord U w (U i x) := rfl

theorem stepWord_append (U : ι → α → α) (v w : List ι) (x : α) :
    stepWord U (v ++ w) x = stepWord U w (stepWord U v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons i v ih => simp [ih]

/-- A state is reachable from the seed when some finite word reaches it. -/
def Reachable (U : ι → α → α) (a x : α) : Prop := ∃ w : List ι, stepWord U w a = x

theorem Reachable.refl (U : ι → α → α) (a : α) : Reachable U a a := ⟨[], rfl⟩

theorem Reachable.step {U : ι → α → α} {a x : α} (h : Reachable U a x) (i : ι) :
    Reachable U a (U i x) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w ++ [i], by simp [stepWord_append]⟩

theorem Reachable.word {U : ι → α → α} {a x : α} (h : Reachable U a x) (w : List ι) :
    Reachable U a (stepWord U w x) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨v ++ w, by simp [stepWord_append]⟩

/-- The run of an infinite schedule from the seed. -/
def run (U : ι → α → α) (a : α) (σ : ℕ → ι) : ℕ → α
  | 0 => a
  | t + 1 => U (σ t) (run U a σ t)

@[simp] theorem run_zero (U : ι → α → α) (a : α) (σ : ℕ → ι) : run U a σ 0 = a := rfl

@[simp] theorem run_succ (U : ι → α → α) (a : α) (σ : ℕ → ι) (t : ℕ) :
    run U a σ (t + 1) = U (σ t) (run U a σ t) := rfl

/-- The finite prefix of a schedule. -/
def played (σ : ℕ → ι) : ℕ → List ι
  | 0 => []
  | t + 1 => played σ t ++ [σ t]

theorem run_eq_stepWord_played (U : ι → α → α) (a : α) (σ : ℕ → ι) (t : ℕ) :
    run U a σ t = stepWord U (played σ t) a := by
  induction t with
  | zero => rfl
  | succ t ih => simp [played, stepWord_append, ih]

theorem reachable_run (U : ι → α → α) (a : α) (σ : ℕ → ι) (t : ℕ) :
    Reachable U a (run U a σ t) :=
  ⟨played σ t, (run_eq_stepWord_played U a σ t).symm⟩

/-- Every station recurs. -/
def Fair (σ : ℕ → ι) : Prop := ∀ i : ι, ∀ T : ℕ, ∃ t, T ≤ t ∧ σ t = i

/-- The run holds `z` from some time on. -/
def Stabilizes (U : ι → α → α) (a : α) (σ : ℕ → ι) (z : α) : Prop :=
  ∃ T, ∀ t, T ≤ t → run U a σ t = z

/-- Every station's action fixes `x`. -/
def CommonFixed (U : ι → α → α) (x : α) : Prop := ∀ i, U i x = x

instance [Fintype ι] [DecidableEq α] (U : ι → α → α) (x : α) : Decidable (CommonFixed U x) :=
  decidable_of_iff (∀ i, U i x = x) Iff.rfl

theorem CommonFixed.stepWord {U : ι → α → α} {x : α} (h : CommonFixed U x) (w : List ι) :
    stepWord U w x = x := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [h i, ih]

theorem CommonFixed.stabilizes {U : ι → α → α} {a : α} {σ : ℕ → ι} {T : ℕ}
    (hT : CommonFixed U (run U a σ T)) : Stabilizes U a σ (run U a σ T) := by
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, run_succ, ih, hT]

/-- A word is a coverage round when every station occurs in it. -/
def Covers (w : List ι) : Prop := ∀ i : ι, i ∈ w

/-- The word factors as `k` coverage rounds and a tail. -/
def Factorization (k : ℕ) (w : List ι) : Prop :=
  ∃ rounds : List (List ι), ∃ tail : List ι,
    rounds.length = k ∧ (∀ r ∈ rounds, Covers r) ∧ w = rounds.flatten ++ tail

/-! ## Schedules from words and fair schedules -/

/-- Play a finite word, then continue with `σ`. -/
def prepend (w : List ι) (σ : ℕ → ι) (t : ℕ) : ι :=
  if h : t < w.length then w[t] else σ (t - w.length)

theorem prepend_lt (w : List ι) (σ : ℕ → ι) {t : ℕ} (h : t < w.length) :
    prepend w σ t = w[t] := by simp [prepend, h]

theorem prepend_ge (w : List ι) (σ : ℕ → ι) {t : ℕ} (h : w.length ≤ t) :
    prepend w σ t = σ (t - w.length) := by simp [prepend, Nat.not_lt.mpr h]

theorem played_prepend (w : List ι) (σ : ℕ → ι) : played (prepend w σ) w.length = w := by
  suffices h : ∀ n, n ≤ w.length → played (prepend w σ) n = w.take n by
    simpa using h w.length le_rfl
  intro n hn
  induction n with
  | zero => simp [played]
  | succ n ih =>
    rw [played, ih (Nat.le_of_succ_le hn), prepend_lt w σ hn, List.take_add_one,
      List.getElem?_eq_getElem hn]
    rfl

theorem run_prepend_length (U : ι → α → α) (a : α) (w : List ι) (σ : ℕ → ι) :
    run U a (prepend w σ) w.length = stepWord U w a := by
  rw [run_eq_stepWord_played, played_prepend]

theorem run_prepend_add (U : ι → α → α) (a : α) (w : List ι) (σ : ℕ → ι) (t : ℕ) :
    run U a (prepend w σ) (w.length + t) = run U (stepWord U w a) σ t := by
  induction t with
  | zero => simpa using run_prepend_length U a w σ
  | succ t ih => rw [← Nat.add_assoc, run_succ, ih, prepend_ge w σ (by omega), run_succ]; simp

theorem fair_prepend {σ : ℕ → ι} (h : Fair σ) (w : List ι) : Fair (prepend w σ) := by
  intro i T
  obtain ⟨t, ht, rfl⟩ := h i T
  exact ⟨w.length + t, by omega, by rw [prepend_ge w σ (by omega)]; simp⟩

theorem stabilizes_prepend {U : ι → α → α} {a z : α} {σ : ℕ → ι} (w : List ι)
    (h : Stabilizes U (stepWord U w a) σ z) : Stabilizes U a (prepend w σ) z := by
  obtain ⟨T, hT⟩ := h
  refine ⟨w.length + T, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_assoc, run_prepend_add]
  exact hT _ (by omega)

theorem stabilizes_of_prepend {U : ι → α → α} {a z : α} {σ : ℕ → ι} (w : List ι)
    (h : Stabilizes U a (prepend w σ) z) : Stabilizes U (stepWord U w a) σ z := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [← run_prepend_add]
  exact hT _ (by omega)

/-- A round-robin schedule over a finite nonempty station set is fair. -/
theorem exists_fair [Fintype ι] [Nonempty ι] : ∃ σ : ℕ → ι, Fair σ := by
  classical
  let e := Fintype.equivFin ι
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨fun t => e.symm ⟨t % Fintype.card ι, Nat.mod_lt _ hpos⟩, fun i T => ?_⟩
  refine ⟨T * Fintype.card ι + (e i).val, ?_, ?_⟩
  · calc T = T * 1 := (Nat.mul_one T).symm
      _ ≤ T * Fintype.card ι := Nat.mul_le_mul_left T hpos
      _ ≤ T * Fintype.card ι + (e i).val := Nat.le_add_right _ _
  · have : (T * Fintype.card ι + (e i).val) % Fintype.card ι = (e i).val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e i).isLt]
    simp only [this]
    exact e.symm_apply_apply i


/-- A stabilized fair run holds a common fixed point. -/
theorem commonFixed_of_stabilizes {U : ι → α → α} {a z : α} {σ : ℕ → ι} (hfair : Fair σ)
    (hz : Stabilizes U a σ z) : CommonFixed U z := by
  obtain ⟨T, hT⟩ := hz
  intro i
  obtain ⟨t, ht, rfl⟩ := hfair i T
  have h1 := hT t ht
  have h2 := hT (t + 1) (by omega)
  rw [run_succ, h1] at h2
  exact h2

/-! ## Potentials and termination

A potential is a natural-valued measure that rises on every strict step from a reachable
state and is bounded on the reachable cone. It is the only termination premise the core
uses; finiteness of the carrier and the unit count on a product of chains each supply one.
-/

section Potential

variable [PartialOrder α]

/-- Every action raises every reachable state. -/
def InflationaryOn (U : ι → α → α) (a : α) : Prop :=
  ∀ x, Reachable U a x → ∀ i, x ≤ U i x

theorem InflationaryOn.le_stepWord {U : ι → α → α} {a : α} (h : InflationaryOn U a)
    {x : α} (hx : Reachable U a x) (w : List ι) : x ≤ stepWord U w x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih => exact (h x hx i).trans (ih (hx.step i))

theorem InflationaryOn.run_mono {U : ι → α → α} {a : α} (h : InflationaryOn U a)
    (σ : ℕ → ι) : Monotone (run U a σ) := by
  refine monotone_nat_of_le_succ fun t => ?_
  exact h _ (reachable_run U a σ t) (σ t)

omit [PartialOrder α] in
/-- `μ` rises on every strict step from a reachable state and never exceeds `M` there. -/
structure IsPotential (U : ι → α → α) (a : α) (μ : α → ℕ) (M : ℕ) : Prop where
  strict : ∀ x, Reachable U a x → ∀ i, U i x ≠ x → μ x < μ (U i x)
  bound : ∀ x, Reachable U a x → μ x ≤ M

omit [PartialOrder α] in
theorem IsPotential.le_step {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (h : IsPotential U a μ M) {x : α} (hx : Reachable U a x) (i : ι) : μ x ≤ μ (U i x) := by
  by_cases hne : U i x = x
  · rw [hne]
  · exact (h.strict x hx i hne).le

omit [PartialOrder α] in
theorem IsPotential.le_stepWord {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (h : IsPotential U a μ M) {x : α} (hx : Reachable U a x) (w : List ι) :
    μ x ≤ μ (stepWord U w x) := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih => exact (h.le_step hx i).trans (ih (hx.step i))

omit [PartialOrder α] in
theorem IsPotential.run_mono {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (h : IsPotential U a μ M) (σ : ℕ → ι) : Monotone (μ ∘ run U a σ) :=
  monotone_nat_of_le_succ fun t => h.le_step (reachable_run U a σ t) (σ t)

omit [PartialOrder α] in
/-- A bounded monotone natural sequence is eventually constant. -/
theorem exists_stable_of_bounded {f : ℕ → ℕ} (hf : Monotone f) {M : ℕ} (hM : ∀ t, f t ≤ M) :
    ∃ T, ∀ t, T ≤ t → f t = f T := by
  obtain ⟨T, hT⟩ := WellFoundedGT.monotone_chain_condition (α := Set.Iic M)
    ⟨fun t => ⟨f t, hM t⟩, fun s t hst => hf hst⟩
  exact ⟨T, fun t ht => (congrArg Subtype.val (hT t ht)).symm⟩

omit [PartialOrder α] in
/-- With a potential, every fair run stabilizes at a common fixed point. -/
theorem IsPotential.fair_stabilizes {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (h : IsPotential U a μ M) {σ : ℕ → ι} (hfair : Fair σ) :
    ∃ z, CommonFixed U z ∧ Stabilizes U a σ z := by
  obtain ⟨T, hT⟩ := exists_stable_of_bounded (h.run_mono σ)
    (fun t => h.bound _ (reachable_run U a σ t))
  have hconst : ∀ t, T ≤ t → run U a σ t = run U a σ T := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, run_succ]
      by_cases hne : U (σ (T + d)) (run U a σ (T + d)) = run U a σ (T + d)
      · rw [hne, ih]
      · exfalso
        have h1 := h.strict _ (reachable_run U a σ (T + d)) (σ (T + d)) hne
        have h2 := hT (T + d + 1) (by omega)
        have h3 := hT (T + d) (by omega)
        simp only [Function.comp] at h2 h3
        rw [run_succ] at h2
        omega
  refine ⟨run U a σ T, commonFixed_of_stabilizes hfair ⟨T, hconst⟩, T, hconst⟩

/-- A finite carrier with inflationary actions has the strict-lower-set potential. -/
theorem isPotential_of_finite [Finite α] {U : ι → α → α} {a : α} (hinfl : InflationaryOn U a) :
    IsPotential U a (fun x => (Set.Iio x).ncard) (Nat.card α) where
  strict x hx i hne := by
    have hlt : x < U i x := lt_of_le_of_ne (hinfl x hx i) (Ne.symm hne)
    have hsub : Set.Iio x ⊆ Set.Iio (U i x) := Set.Iio_subset_Iio hlt.le
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr ⟨x, hlt, lt_irrefl x⟩)
      (Set.toFinite _)
  bound x _ := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- A stabilized run stays below any barrier every reachable action respects. -/
theorem run_le_of_barrier {U : ι → α → α} {a y : α} (σ : ℕ → ι) (ha : a ≤ y)
    (hbar : ∀ x, Reachable U a x → x ≤ y → ∀ i, U i x ≤ y) (t : ℕ) : run U a σ t ≤ y := by
  induction t with
  | zero => exact ha
  | succ t ih => exact hbar _ (reachable_run U a σ t) ih (σ t)

end Potential

/-! ## The exact least-closure condition -/

section LeastClosure

variable [PartialOrder α]

/-- Common-fixed-point barrier preservation: no action from a reachable state crosses a
common fixed point above that state. -/
def CFPB (U : ι → α → α) (a : α) : Prop :=
  ∀ x, Reachable U a x → ∀ y, x ≤ y → CommonFixed U y → ∀ i, U i x ≤ y

/-- `p` is the least common fixed point above `a`. -/
def LeastCommonFixed (U : ι → α → α) (a p : α) : Prop :=
  CommonFixed U p ∧ a ≤ p ∧ ∀ y, a ≤ y → CommonFixed U y → p ≤ y

/-- Every fair run from `a` stabilizes at the least common fixed point above `a`. -/
def LeastClosure (U : ι → α → α) (a : α) : Prop :=
  ∃ p, LeastCommonFixed U a p ∧ ∀ σ, Fair σ → Stabilizes U a σ p

theorem LeastCommonFixed.unique {U : ι → α → α} {a p q : α} (hp : LeastCommonFixed U a p)
    (hq : LeastCommonFixed U a q) : p = q :=
  le_antisymm (hp.2.2 q hq.2.1 hq.1) (hq.2.2 p hp.2.1 hp.1)

theorem CFPB.stabilizes_least {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (hinfl : InflationaryOn U a) (hpot : IsPotential U a μ M) (hcfpb : CFPB U a)
    {σ : ℕ → ι} (hfair : Fair σ) :
    ∃ p, LeastCommonFixed U a p ∧ Stabilizes U a σ p := by
  obtain ⟨z, hz, T, hT⟩ := hpot.fair_stabilizes hfair
  refine ⟨z, ⟨hz, ?_, fun y hay hy => ?_⟩, T, hT⟩
  · rw [← hT T le_rfl]
    exact (hinfl.run_mono σ) (Nat.zero_le T)
  · rw [← hT T le_rfl]
    exact run_le_of_barrier σ hay (fun x hx hxy i => hcfpb x hx y hxy hy i) T

/-- The exact least-closure theorem. With reachable-inflationary actions, a potential, and
at least one station, every fair run reaches the least common fixed point above the seed
if and only if barrier preservation holds on the reachable cone. -/
theorem cfpb_iff_leastClosure [Fintype ι] [Nonempty ι] {U : ι → α → α} {a : α} {μ : α → ℕ}
    {M : ℕ} (hinfl : InflationaryOn U a) (hpot : IsPotential U a μ M) :
    CFPB U a ↔ LeastClosure U a := by
  constructor
  · intro hcfpb
    obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
    obtain ⟨p, hp, _⟩ := hcfpb.stabilizes_least hinfl hpot hσ₀
    refine ⟨p, hp, fun σ hσ => ?_⟩
    obtain ⟨q, hq, hst⟩ := hcfpb.stabilizes_least hinfl hpot hσ
    rwa [hp.unique hq]
  · rintro ⟨p, hp, hall⟩ x hx y hxy hy i
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
    obtain ⟨T, hT⟩ := hall _ (fair_prepend hσ₀ (w ++ [i]))
    have hay : a ≤ y := (hinfl.le_stepWord (Reachable.refl U a) w).trans hxy
    have hpy : p ≤ y := hp.2.2 y hay hy
    have h1 : run U a (prepend (w ++ [i]) σ₀) (w ++ [i]).length = U i (stepWord U w a) := by
      rw [run_prepend_length, stepWord_append]; rfl
    have hle : run U a (prepend (w ++ [i]) σ₀) (w ++ [i]).length ≤ p := by
      rw [← hT (max T (w ++ [i]).length) (le_max_left _ _)]
      exact hinfl.run_mono _ (le_max_right _ _)
    rw [h1] at hle
    exact hle.trans hpy

/-- Every reachable state stays below every common fixed point above the seed. -/
theorem Reachable.le_of_cfpb {U : ι → α → α} {a x y : α} (hcfpb : CFPB U a) (hay : a ≤ y)
    (hy : CommonFixed U y) (hx : Reachable U a x) : x ≤ y := by
  obtain ⟨w, rfl⟩ := hx
  induction w using List.reverseRecOn with
  | nil => exact hay
  | append_singleton w i ih =>
    rw [stepWord_append, stepWord_cons, stepWord_nil]
    exact hcfpb _ ⟨w, rfl⟩ y ih hy i

/-- Global monotonicity gives barrier preservation at once. -/
theorem CFPB.of_monotone {U : ι → α → α} (a : α) (hmono : ∀ i, Monotone (U i)) : CFPB U a :=
  fun _ _ _ hxy hy i => (hmono i hxy).trans_eq (hy i)

/-- Finite fair chaotic closure: monotone inflationary actions on a finite carrier reach
the least common fixed point above the seed on every fair schedule. -/
theorem leastClosure_of_monotone [Finite α] [Fintype ι] [Nonempty ι] {U : ι → α → α} (a : α)
    (hinfl : ∀ i x, x ≤ U i x) (hmono : ∀ i, Monotone (U i)) : LeastClosure U a :=
  (cfpb_iff_leastClosure (fun x _ i => hinfl i x)
    (isPotential_of_finite fun x _ i => hinfl i x)).mp (CFPB.of_monotone a hmono)

end LeastClosure


/-! ## The exact determinacy condition

Strict steps form a reduction relation on the reachable cone. With a potential the
relation terminates, so Newman's lemma makes local confluence exact for schedule
independence of the endpoint. Determinacy asks for one endpoint; it does not ask that
the endpoint be least.
-/

section Determinacy

/-- A strict step: some station changes the state. -/
def Step (U : ι → α → α) (x y : α) : Prop := ∃ i, U i x ≠ x ∧ U i x = y

/-- Strict reduction: the reflexive-transitive closure of strict steps. -/
abbrev Reduces (U : ι → α → α) : α → α → Prop := Relation.ReflTransGen (Step U)

theorem Step.reachable {U : ι → α → α} {a x y : α} (hx : Reachable U a x) (h : Step U x y) :
    Reachable U a y := by
  obtain ⟨i, _, rfl⟩ := h
  exact hx.step i

theorem Reduces.reachable {U : ι → α → α} {a x y : α} (hx : Reachable U a x)
    (h : Reduces U x y) : Reachable U a y := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact hs.reachable ih

/-- Firing any word is a strict reduction. -/
theorem reduces_stepWord (U : ι → α → α) (w : List ι) (x : α) :
    Reduces U x (stepWord U w x) := by
  induction w generalizing x with
  | nil => exact Relation.ReflTransGen.refl
  | cons i w ih =>
    by_cases h : U i x = x
    · simpa [h] using ih x
    · exact Relation.ReflTransGen.head ⟨i, h, rfl⟩ (ih _)

/-- A common fixed point is a normal form of strict reduction. -/
theorem CommonFixed.reduces_eq {U : ι → α → α} {x y : α} (hx : CommonFixed U x)
    (h : Reduces U x y) : y = x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨i, hne, rfl⟩ := hs
    rw [ih] at hne ⊢
    exact absurd (hx i) hne

/-- Every fair schedule from the seed stabilizes at one state. -/
def Determinate (U : ι → α → α) (a : α) : Prop :=
  ∃ z, ∀ σ, Fair σ → Stabilizes U a σ z

/-- Local confluence of strict steps on a set. -/
def LocalConfluentOn (U : ι → α → α) (R : α → Prop) : Prop :=
  ∀ x, R x → ∀ y z, Step U x y → Step U x z → Relation.Join (Reduces U) y z

/-- Confluence of strict reduction on a set. -/
def ConfluentOn (U : ι → α → α) (R : α → Prop) : Prop :=
  ∀ x, R x → ∀ y z, Reduces U x y → Reduces U x z → Relation.Join (Reduces U) y z

theorem Reduces.potential_le {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (hpot : IsPotential U a μ M) {x y : α} (hx : Reachable U a x) (h : Reduces U x y) :
    μ x ≤ μ y := by
  induction h with
  | refl => exact le_rfl
  | tail hxy hs ih =>
    obtain ⟨i, _, rfl⟩ := hs
    exact ih.trans (hpot.le_step (Reduces.reachable hx hxy) i)

/-- Newman's lemma on the reachable cone, by induction on the remaining potential. -/
theorem ConfluentOn.of_localConfluentOn {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (hpot : IsPotential U a μ M) (hloc : LocalConfluentOn U (Reachable U a)) :
    ConfluentOn U (Reachable U a) := by
  suffices main : ∀ n x, Reachable U a x → M - μ x = n →
      ∀ y z, Reduces U x y → Reduces U x z → Relation.Join (Reduces U) y z from
    fun x hx => main _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn y z hxy hxz
  rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨y₁, hxy₁, hy₁y⟩
  · exact ⟨z, hxz, Relation.ReflTransGen.refl⟩
  rcases Relation.ReflTransGen.cases_head hxz with rfl | ⟨z₁, hxz₁, hz₁z⟩
  · exact ⟨y, Relation.ReflTransGen.refl, hxy⟩
  have hlt : ∀ {v}, Step U x v → M - μ v < n := by
    intro v hv
    obtain ⟨i, hne, rfl⟩ := hv
    have := hpot.strict x hx i hne
    have := hpot.bound _ (hx.step i)
    omega
  obtain ⟨q, hy₁q, hz₁q⟩ := hloc x hx y₁ z₁ hxy₁ hxz₁
  obtain ⟨r, hyr, hqr⟩ := ih _ (hlt hxy₁) y₁ (hxy₁.reachable hx) rfl y q hy₁y hy₁q
  obtain ⟨t, hzt, hrt⟩ := ih _ (hlt hxz₁) z₁ (hxz₁.reachable hx) rfl z r hz₁z (hz₁q.trans hqr)
  exact ⟨t, hyr.trans hrt, hzt⟩

/-- Every strict step is joinable at the stabilized endpoint of any fair continuation. -/
theorem reduces_of_stabilizes {U : ι → α → α} {a z : α} {σ : ℕ → ι} (h : Stabilizes U a σ z) :
    Reduces U a z := by
  obtain ⟨T, hT⟩ := h
  rw [← hT T le_rfl, run_eq_stepWord_played]
  exact reduces_stepWord U _ a

/-- The exact determinacy theorem: with a potential and at least one station, every fair
schedule from the seed reaches one state if and only if strict steps are locally confluent
on the reachable cone. -/
theorem determinate_iff_localConfluent [Fintype ι] [Nonempty ι] {U : ι → α → α} {a : α}
    {μ : α → ℕ} {M : ℕ} (hpot : IsPotential U a μ M) :
    Determinate U a ↔ LocalConfluentOn U (Reachable U a) := by
  constructor
  · rintro ⟨p, hall⟩ x hx y z hxy hxz
    obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
    obtain ⟨w, rfl⟩ := hx
    have key : ∀ v, Step U (stepWord U w a) v → Reduces U v p := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := hv
      have h := stabilizes_of_prepend (w ++ [i]) (hall _ (fair_prepend hσ₀ (w ++ [i])))
      rw [stepWord_append] at h
      exact reduces_of_stabilizes h
    exact ⟨p, key y hxy, key z hxz⟩
  · intro hloc
    have hconf := ConfluentOn.of_localConfluentOn hpot hloc
    obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
    obtain ⟨p, hp, hst⟩ := hpot.fair_stabilizes hσ₀
    refine ⟨p, fun σ hσ => ?_⟩
    obtain ⟨q, hq, hstq⟩ := hpot.fair_stabilizes hσ
    obtain ⟨r, hpr, hqr⟩ := hconf a (Reachable.refl U a) p q (reduces_of_stabilizes hst)
      (reduces_of_stabilizes hstq)
    rw [hp.reduces_eq hpr] at hqr
    rwa [hq.reduces_eq hqr]

end Determinacy

/-! ## Coverage rounds

A coverage round is a factor of the word in which every station fires. A potential bounds
the number of rounds that begin at a state that is not yet common fixed.
-/

section Rounds

theorem stepWord_flatten (U : ι → α → α) (rounds : List (List ι)) (x : α) :
    stepWord U rounds.flatten x = rounds.foldl (fun y r => stepWord U r y) x := by
  induction rounds generalizing x with
  | nil => rfl
  | cons r rounds ih => simp [List.flatten_cons, stepWord_append, ih]

/-- A coverage round from a state that is not common fixed contains a strict step, so the
potential rises across it. -/
theorem IsPotential.lt_of_covers {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (hpot : IsPotential U a μ M) {x : α} (hx : Reachable U a x) (hnf : ¬CommonFixed U x)
    {r : List ι} (hr : Covers r) : μ x < μ (stepWord U r x) := by
  obtain ⟨i, hi⟩ : ∃ i, U i x ≠ x := not_forall.mp hnf
  have hmem := hr i
  clear hr hnf
  induction r generalizing x with
  | nil => simp at hmem
  | cons j r ih =>
    rw [stepWord_cons]
    by_cases hj : U j x = x
    · rw [hj]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd hj hi
      · exact ih hx hi hmem'
    · exact (hpot.strict x hx j hj).trans_le (hpot.le_stepWord (hx.step j) r)

/-- After `M` coverage rounds the state is common fixed, whatever the interleaving: each
nonterminal round spends one unit of a potential bounded by `M` on the cone. -/
theorem IsPotential.fixed_of_factorization {U : ι → α → α} {a : α} {μ : α → ℕ} {M : ℕ}
    (hpot : IsPotential U a μ M) {w : List ι} (hw : Factorization M w) :
    CommonFixed U (stepWord U w a) := by
  obtain ⟨rounds, tail, hlen, hcov, rfl⟩ := hw
  rw [stepWord_append]
  suffices h : CommonFixed U (stepWord U rounds.flatten a) by
    rw [h.stepWord]; exact h
  have key : ∀ (rs : List (List ι)) (x : α), Reachable U a x → (∀ r ∈ rs, Covers r) →
      CommonFixed U (stepWord U rs.flatten x) ∨ μ x + rs.length ≤ μ (stepWord U rs.flatten x) := by
    intro rs
    induction rs with
    | nil => intro x _ _; right; simp
    | cons r rs ih =>
      intro x hx hcov
      rw [List.flatten_cons, stepWord_append]
      by_cases hnf : CommonFixed U x
      · left
        rw [hnf.stepWord r, (hnf.stepWord rs.flatten)]
        exact hnf
      · rcases ih (stepWord U r x) (hx.word r) (fun r' hr' => hcov r' (List.mem_cons_of_mem r hr'))
          with h | h
        · exact Or.inl h
        · right
          have := hpot.lt_of_covers hx hnf (hcov r (List.mem_cons_self))
          simp only [List.length_cons]
          omega
  rcases key rounds a (Reachable.refl U a) hcov with h | h
  · exact h
  · by_contra hnf
    obtain ⟨i, hi⟩ : ∃ i, U i (stepWord U rounds.flatten a) ≠ stepWord U rounds.flatten a :=
      not_forall.mp hnf
    have h1 := hpot.strict _ ((Reachable.refl U a).word rounds.flatten) i hi
    have h2 := hpot.bound _ (((Reachable.refl U a).word rounds.flatten).step i)
    rw [hlen] at h
    omega

theorem played_length (σ : ℕ → ι) (n : ℕ) : (played σ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [played, ih]

theorem played_getElem (σ : ℕ → ι) {n k : ℕ} (h : k < n) :
    (played σ n)[k]'(by rw [played_length]; exact h) = σ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [played]
    by_cases hk : k < n
    · rw [List.getElem_append_left (by rw [played_length]; exact hk)]
      exact ih hk
    · have : k = n := by omega
      subst this
      rw [List.getElem_append_right (by simp [played_length])]
      simp [played_length]

theorem played_take (σ : ℕ → ι) {m n : ℕ} (h : m ≤ n) : (played σ n).take m = played σ m := by
  apply List.ext_getElem
  · simp [played_length, Nat.min_eq_left h]
  · intro k hk hk'
    simp only [played_length] at hk'
    rw [List.getElem_take, played_getElem σ (by omega), played_getElem σ hk']

theorem played_eq_append (σ : ℕ → ι) {m n : ℕ} (h : m ≤ n) :
    played σ n = played σ m ++ (played σ n).drop m := by
  rw [← played_take σ h, List.take_append_drop]

theorem mem_drop_played (σ : ℕ → ι) {m n k : ℕ} (hmk : m ≤ k) (hkn : k < n) :
    σ k ∈ (played σ n).drop m := by
  rw [List.mem_iff_getElem]
  refine ⟨k - m, by simp [played_length]; omega, ?_⟩
  rw [List.getElem_drop, played_getElem σ (by omega)]
  congr 1
  omega

/-- Every fair schedule plays a coverage round after any time. -/
theorem Fair.exists_covers [Fintype ι] {σ : ℕ → ι} (hfair : Fair σ) (T : ℕ) :
    ∃ n, T ≤ n ∧ Covers ((played σ n).drop T) := by
  classical
  choose t ht using fun i => hfair i T
  refine ⟨max T (Finset.univ.sup t + 1), le_max_left _ _, fun i => ?_⟩
  have h1 := Finset.le_sup (f := t) (Finset.mem_univ i)
  have h2 : t i < max T (Finset.univ.sup t + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le h1) (le_max_right T _)
  have := mem_drop_played σ (ht i).1 h2
  rwa [(ht i).2] at this

/-- Every fair schedule plays arbitrarily many coverage rounds. -/
theorem Fair.factorization [Fintype ι] {σ : ℕ → ι} (hfair : Fair σ) (k : ℕ) :
    ∃ n, Factorization k (played σ n) := by
  suffices h : ∃ n rounds, rounds.length = k ∧ (∀ r ∈ rounds, Covers r) ∧
      played σ n = List.flatten rounds by
    obtain ⟨n, rounds, hlen, hcov, heq⟩ := h
    exact ⟨n, rounds, [], hlen, hcov, by simp [heq]⟩
  induction k with
  | zero => exact ⟨0, [], rfl, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨n, rounds, hlen, hcov, heq⟩ := ih
    obtain ⟨n', hn', hcov'⟩ := hfair.exists_covers n
    refine ⟨n', rounds ++ [(played σ n').drop n], by simp [hlen], ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hcov r hr
      · rw [List.mem_singleton.mp hr]; exact hcov'
    · rw [List.flatten_append, ← heq, List.flatten_singleton]
      exact played_eq_append σ hn'

/-- With a potential bounded by `M`, every fair run is common fixed by the end of its
`M`-th coverage round. -/
theorem IsPotential.fair_fixed_within_rounds [Fintype ι] {U : ι → α → α} {a : α} {μ : α → ℕ}
    {M : ℕ} (hpot : IsPotential U a μ M) {σ : ℕ → ι} (hfair : Fair σ) :
    ∃ n, Factorization M (played σ n) ∧ CommonFixed U (run U a σ n) := by
  obtain ⟨n, hn⟩ := hfair.factorization M
  exact ⟨n, hn, by rw [run_eq_stepWord_played]; exact hpot.fixed_of_factorization hn⟩

end Rounds


/-! ## Products: coordinate potentials and the local family of a synchronous map

A synchronous round `F` on a product writes every coordinate at once. Its local family
lets station `i` write only coordinate `i` of `F`. The two have the same fixed points, and
the chaotic closure of the local family is the synchronous fixed point above the seed.
-/

section Products

variable {L : ι → Type*} [∀ i, PartialOrder (L i)]

/-- A sum of strictly monotone coordinate ranks rises on every strict product step. -/
theorem coordPotential_strictMono [Fintype ι] (r : ∀ i, L i → ℕ) (hr : ∀ i, StrictMono (r i))
    {x y : ∀ i, L i} (hxy : x < y) : ∑ i, r i (x i) < ∑ i, r i (y i) := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hxy
  exact Finset.sum_lt_sum (fun j _ => (hr j).monotone (hle j)) ⟨i, Finset.mem_univ i, hr i hi⟩

variable [DecidableEq ι]

/-- Station `i` writes coordinate `i` of the synchronous map. -/
def localOf (F : (∀ i, L i) → ∀ i, L i) (i : ι) (x : ∀ i, L i) : ∀ i, L i :=
  Function.update x i (F x i)

omit [∀ i, PartialOrder (L i)] in
/-- The local family and the synchronous map have the same fixed points. -/
theorem commonFixed_localOf_iff {F : (∀ i, L i) → ∀ i, L i} {x : ∀ i, L i} :
    CommonFixed (localOf F) x ↔ F x = x := by
  constructor
  · intro h
    funext i
    have := congrFun (h i) i
    simpa [localOf] using this
  · intro h i
    simp [localOf, h]

theorem localOf_inflationary {F : (∀ i, L i) → ∀ i, L i} (hF : ∀ x, x ≤ F x) (i : ι)
    (x : ∀ i, L i) : x ≤ localOf F i x := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa [localOf] using hF x j
  · simp [localOf, hj]

theorem localOf_mono {F : (∀ i, L i) → ∀ i, L i} (hF : Monotone F) (i : ι) :
    Monotone (localOf F i) := by
  intro x y hxy j
  by_cases hj : j = i
  · subst hj; simpa [localOf] using hF hxy j
  · simpa [localOf, hj] using hxy j

/-- A synchronous fixed point reached from the seed is the least common fixed point of the
local family above the seed. -/
theorem leastCommonFixed_localOf {F : (∀ i, L i) → ∀ i, L i} (hmono : Monotone F)
    (hinfl : ∀ x, x ≤ F x) {a : ∀ i, L i} {n : ℕ} (hfix : F (F^[n] a) = F^[n] a) :
    LeastCommonFixed (localOf F) a (F^[n] a) := by
  refine ⟨commonFixed_localOf_iff.mpr hfix, ?_, fun y hay hy => ?_⟩
  · clear hfix
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hinfl _)
  · have hyF : F y = y := commonFixed_localOf_iff.mp hy
    clear hfix
    induction n with
    | zero => exact hay
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hmono ih).trans_eq hyF

/-- The chaotic interleaving of the local family stabilizes at the synchronous fixed point
on every fair schedule, given a potential on the cone. -/
theorem local_endpoint_eq_sync [Fintype ι] [Nonempty ι] {F : (∀ i, L i) → ∀ i, L i}
    (hmono : Monotone F) (hinfl : ∀ x, x ≤ F x) {a : ∀ i, L i} {μ : (∀ i, L i) → ℕ} {M : ℕ}
    (hpot : IsPotential (localOf F) a μ M) {n : ℕ} (hfix : F (F^[n] a) = F^[n] a) :
    ∀ σ, Fair σ → Stabilizes (localOf F) a σ (F^[n] a) := by
  obtain ⟨p, hp, hall⟩ := (cfpb_iff_leastClosure (fun x _ i => localOf_inflationary hinfl i x)
    hpot).mp (CFPB.of_monotone a (localOf_mono hmono))
  rw [(leastCommonFixed_localOf hmono hinfl hfix).unique hp]
  exact hall

end Products

/-! ## Heterogeneous operators

With station-varying actions, connectivity says nothing. Agreement for every seed is
exactly the diagonality of every common fixed point, and the same for chain states.
-/

section Heterogeneous

variable {S : Type*} [PartialOrder S]

/-- All coordinates equal. -/
def Diagonal (x : ι → S) : Prop := ∀ i j, x i = x j

/-- All coordinates pairwise comparable. -/
def ChainState (x : ι → S) : Prop := ∀ i j, x i ≤ x j ∨ x j ≤ x i

theorem LeastCommonFixed.self {U : ι → (ι → S) → ι → S} {x : ι → S} (hx : CommonFixed U x) :
    LeastCommonFixed U x x :=
  ⟨hx, le_rfl, fun _ h _ => h⟩

/-- Every least closure is diagonal exactly when every common fixed point is. -/
theorem allSeeds_diagonal_iff {U : ι → (ι → S) → ι → S} :
    (∀ a p, LeastCommonFixed U a p → Diagonal p) ↔ ∀ x, CommonFixed U x → Diagonal x :=
  ⟨fun h x hx => h x x (LeastCommonFixed.self hx), fun h _ p hp => h p hp.1⟩

/-- Every least closure is a chain state exactly when every common fixed point is. -/
theorem allSeeds_chain_iff {U : ι → (ι → S) → ι → S} :
    (∀ a p, LeastCommonFixed U a p → ChainState p) ↔ ∀ x, CommonFixed U x → ChainState x :=
  ⟨fun h x hx => h x x (LeastCommonFixed.self hx), fun h _ p hp => h p hp.1⟩

end Heterogeneous

/-! ## Join exchange over a directed influence graph

Station `i` reads its neighbourhood `N i`, which contains `i`, and replaces its value by
the join. The endpoint is the ancestor join; all seeds agree exactly when the influence
graph is strongly connected; agreement takes at most diameter many coverage rounds.
-/

section JoinExchange

variable {S : Type*} [SemilatticeSup S] [DecidableEq ι]
variable (N : ι → Finset ι) (hself : ∀ i, i ∈ N i)

/-- Station `i` takes the join of its neighbourhood. -/
def joinUpdate (i : ι) (x : ι → S) : ι → S :=
  Function.update x i ((N i).sup' ⟨i, hself i⟩ x)

/-- `j` influences `i`. -/
def Edge (j i : ι) : Prop := j ∈ N i

/-- `j` reaches `i` along influence edges. -/
abbrev Anc : ι → ι → Prop := Relation.ReflTransGen (Edge N)

/-- Every station reaches every station. -/
def StronglyConnected : Prop := ∀ i j, Anc N i j

/-- `j` reaches `i` by a walk of at most `n` edges. -/
inductive Within : ℕ → ι → ι → Prop
  | refl (i : ι) : Within 0 i i
  | step {n : ℕ} {j k i : ι} : Within n j k → Edge N k i → Within (n + 1) j i

/-- Every station reaches every station within `D` edges. -/
def Diameter (D : ℕ) : Prop := ∀ j i, Within N D j i

omit [DecidableEq ι] in
include hself in
theorem Within.mono {n m : ℕ} (hnm : n ≤ m) {j i : ι} (h : Within N n j i) : Within N m j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d with
  | zero => exact h
  | succ d ih => exact Within.step ih (hself i)

omit [DecidableEq ι] in
theorem Within.anc {n : ℕ} {j i : ι} (h : Within N n j i) : Anc N j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step _ he ih => exact ih.tail he

omit [DecidableEq ι] in
theorem Anc.within {j i : ι} (h : Anc N j i) : ∃ n, Within N n j i := by
  induction h with
  | refl => exact ⟨0, Within.refl _⟩
  | tail _ he ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, hn.step he⟩

omit [DecidableEq ι] in
include hself in
theorem stronglyConnected_iff_diameter [Fintype ι] :
    StronglyConnected N ↔ ∃ D, Diameter N D := by
  constructor
  · intro h
    choose n hn using fun p : ι × ι => (h p.1 p.2).within
    refine ⟨Finset.univ.sup n, fun j i => ?_⟩
    exact (hn (j, i)).mono N hself (Finset.le_sup (Finset.mem_univ (j, i)))
  · rintro ⟨D, hD⟩ i j
    exact (hD i j).anc N

theorem joinUpdate_apply_self (i : ι) (x : ι → S) :
    joinUpdate N hself i x i = (N i).sup' ⟨i, hself i⟩ x := by simp [joinUpdate]

theorem joinUpdate_apply_ne {i j : ι} (h : j ≠ i) (x : ι → S) : joinUpdate N hself i x j = x j := by
  simp [joinUpdate, h]

theorem le_joinUpdate (i : ι) (x : ι → S) : x ≤ joinUpdate N hself i x := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [joinUpdate_apply_self]; exact Finset.le_sup' x (hself j)
  · rw [joinUpdate_apply_ne N hself hj]

theorem joinUpdate_mono (i : ι) : Monotone (joinUpdate (S := S) N hself i) := by
  intro x y hxy j
  by_cases hj : j = i
  · subst hj
    rw [joinUpdate_apply_self, joinUpdate_apply_self]
    exact Finset.sup'_le _ _ fun k hk => (hxy k).trans (Finset.le_sup' y hk)
  · rw [joinUpdate_apply_ne N hself hj, joinUpdate_apply_ne N hself hj]; exact hxy j

/-- Coordinates never decrease along any word. -/
theorem le_stepWord_joinUpdate (w : List ι) (x : ι → S) (j : ι) :
    x j ≤ stepWord (joinUpdate N hself) w x j := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih => exact (le_joinUpdate N hself i x j).trans (ih _)

/-- A common fixed point is nondecreasing along every influence edge. -/
theorem CommonFixed.edge_le {y : ι → S} (hy : CommonFixed (joinUpdate N hself) y) {j i : ι}
    (he : Edge N j i) : y j ≤ y i := by
  have := congrFun (hy i) i
  rw [joinUpdate_apply_self] at this
  rw [← this]
  exact Finset.le_sup' y he

theorem CommonFixed.anc_le {y : ι → S} (hy : CommonFixed (joinUpdate N hself) y) {j i : ι}
    (h : Anc N j i) : y j ≤ y i := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hy.edge_le N hself he)

/-- The fixed points are exactly the edge-nondecreasing vectors. -/
theorem commonFixed_joinUpdate_iff {y : ι → S} :
    CommonFixed (joinUpdate N hself) y ↔ ∀ j i, Edge N j i → y j ≤ y i := by
  refine ⟨fun hy j i he => hy.edge_le N hself he, fun h i => ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj
    rw [joinUpdate_apply_self]
    exact le_antisymm (Finset.sup'_le _ _ fun k hk => h k j hk) (Finset.le_sup' y (hself j))
  · exact joinUpdate_apply_ne N hself hj y

variable [Fintype ι]

open Classical in
/-- The stations reaching `i`, including `i`. -/
noncomputable def ancestors (i : ι) : Finset ι := Finset.univ.filter fun j => Anc N j i

omit [DecidableEq ι] in
theorem self_mem_ancestors (i : ι) : i ∈ ancestors N i := by
  classical
  simp only [ancestors, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

omit [DecidableEq ι] in
theorem mem_ancestors {j i : ι} : j ∈ ancestors N i ↔ Anc N j i := by
  classical
  simp [ancestors]

/-- The join of the seeds that can reach `i`. -/
noncomputable def ancJoin (a : ι → S) (i : ι) : S :=
  (ancestors N i).sup' ⟨i, self_mem_ancestors N i⟩ a

omit [DecidableEq ι] in
theorem le_ancJoin (a : ι → S) {j i : ι} (h : Anc N j i) : a j ≤ ancJoin N a i :=
  Finset.le_sup' a ((mem_ancestors N).mpr h)

omit [DecidableEq ι] in
theorem ancJoin_le (a : ι → S) {i : ι} {b : S} (h : ∀ j, Anc N j i → a j ≤ b) :
    ancJoin N a i ≤ b :=
  Finset.sup'_le _ _ fun j hj => h j ((mem_ancestors N).mp hj)

/-- The ancestor join is the least common fixed point above the seed. -/
theorem ancJoin_leastCommonFixed (a : ι → S) :
    LeastCommonFixed (joinUpdate N hself) a (ancJoin N a) := by
  refine ⟨(commonFixed_joinUpdate_iff N hself).mpr fun j i he => ?_, fun i => ?_, fun y hay hy i => ?_⟩
  · exact ancJoin_le N a fun k hk => le_ancJoin N a (hk.tail he)
  · exact le_ancJoin N a Relation.ReflTransGen.refl
  · exact ancJoin_le N a fun j hj => (hay j).trans (hy.anc_le N hself hj)

/-- Every fair join-exchange schedule from `a` stabilizes at the ancestor join. -/
theorem joinExchange_endpoint [Finite S] [Nonempty ι] (a : ι → S) :
    ∀ σ, Fair σ → Stabilizes (joinUpdate N hself) a σ (ancJoin N a) := by
  obtain ⟨p, hp, hall⟩ := leastClosure_of_monotone a (fun i x => le_joinUpdate N hself i x)
    (joinUpdate_mono N hself)
  rw [(ancJoin_leastCommonFixed N hself a).unique hp]
  exact hall

/-- All seeds agree exactly when the influence graph is strongly connected. The carrier
must have a strict pair; on a one-point carrier every vector is diagonal. -/
theorem agree_iff_stronglyConnected [Nonempty ι] (hnt : ∃ b c : S, b < c) :
    (∀ a : ι → S, Diagonal (ancJoin N a)) ↔ StronglyConnected N := by
  constructor
  · intro h
    by_contra hsc
    obtain ⟨b, c, hbc⟩ := hnt
    simp only [StronglyConnected, not_forall] at hsc
    obtain ⟨j, i, hji⟩ := hsc
    have hi : ancJoin N (fun k => if k = j then c else b) i = b := by
      refine le_antisymm (ancJoin_le N _ fun k hk => ?_) (le_ancJoin N _ Relation.ReflTransGen.refl |>.trans_eq' ?_)
      · have : k ≠ j := fun hkj => hji (hkj ▸ hk)
        simp [this]
      · have : i ≠ j := fun hij => hji (hij ▸ Relation.ReflTransGen.refl)
        simp [this]
    have hj : c ≤ ancJoin N (fun k => if k = j then c else b) j := by
      simpa using le_ancJoin N (fun k => if k = j then c else b) (Relation.ReflTransGen.refl (a := j))
    have hji' := h (fun k => if k = j then c else b) j i
    rw [hi] at hji'
    rw [hji'] at hj
    exact lt_irrefl b (hbc.trans_le hj)
  · intro hsc a i j
    have key : ∀ k, ancJoin N a k = Finset.univ.sup' Finset.univ_nonempty a := by
      intro k
      refine le_antisymm (ancJoin_le N a fun l _ => Finset.le_sup' a (Finset.mem_univ l)) ?_
      exact Finset.sup'_le _ _ fun l _ => le_ancJoin N a (hsc l k)
    rw [key i, key j]

omit [Fintype ι] in
/-- In one coverage round every station absorbs each neighbour's value at the start. -/
theorem covers_absorbs {r : List ι} {i : ι} (hi : i ∈ r) {k : ι} (hk : k ∈ N i) (x : ι → S) :
    x k ≤ stepWord (joinUpdate N hself) r x i := by
  induction r generalizing x with
  | nil => simp at hi
  | cons j r ih =>
    rw [stepWord_cons]
    by_cases hj : j = i
    · subst hj
      have h1 : x k ≤ joinUpdate N hself j x j := by
        rw [joinUpdate_apply_self]; exact Finset.le_sup' x hk
      exact h1.trans (le_stepWord_joinUpdate N hself r _ j)
    · rcases List.mem_cons.mp hi with rfl | hi'
      · exact absurd rfl hj
      · exact (le_joinUpdate N hself j x k).trans (ih hi' _)

omit [Fintype ι] in
/-- After `n` coverage rounds, station `i` dominates every seed within `n` edges. -/
theorem within_le_of_rounds (a : ι → S) {rounds : List (List ι)} (hcov : ∀ r ∈ rounds, Covers r) :
    ∀ {j i : ι}, Within N rounds.length j i →
      a j ≤ stepWord (joinUpdate N hself) rounds.flatten a i := by
  induction rounds using List.reverseRecOn with
  | nil =>
    intro j i h
    cases h
    exact le_rfl
  | append_singleton rounds r ih =>
    intro j i h
    rw [List.length_append, List.length_singleton] at h
    rw [List.flatten_append, List.flatten_singleton, stepWord_append]
    cases h with
    | step hjk hki =>
      rename_i k
      have h1 := ih (fun r' hr' => hcov r' (List.mem_append_left _ hr')) hjk
      have hr : Covers r := hcov r (List.mem_append_right _ (List.mem_singleton_self r))
      exact h1.trans (covers_absorbs N hself (hr i) hki _)

omit [Fintype ι] in
/-- Firing any word from a state below a common fixed point stays below it. -/
theorem stepWord_le_of_commonFixed {x y : ι → S} (hxy : x ≤ y)
    (hy : CommonFixed (joinUpdate N hself) y) (w : List ι) :
    stepWord (joinUpdate N hself) w x ≤ y := by
  induction w generalizing x with
  | nil => exact hxy
  | cons i w ih => exact ih ((joinUpdate_mono N hself i hxy).trans_eq (hy i))

/-- A strongly connected join exchange is diagonal at the global join after diameter many
coverage rounds, whatever the interleaving inside the rounds and whatever the tail. -/
theorem joinExchange_diagonal_of_diameter [Nonempty ι] {D : ℕ} (hD : Diameter N D) (a : ι → S) {w : List ι}
    (hw : Factorization D w) :
    stepWord (joinUpdate N hself) w a = fun _ => Finset.univ.sup' Finset.univ_nonempty a := by
  obtain ⟨rounds, tail, hlen, hcov, rfl⟩ := hw
  funext i
  apply le_antisymm
  · have htop : CommonFixed (joinUpdate N hself) (fun _ => Finset.univ.sup' Finset.univ_nonempty a) :=
      (commonFixed_joinUpdate_iff N hself).mpr fun _ _ _ => le_rfl
    exact stepWord_le_of_commonFixed N hself (fun j => Finset.le_sup' a (Finset.mem_univ j)) htop _ i
  · rw [stepWord_append]
    refine Finset.sup'_le _ _ fun j _ => ?_
    have h1 := within_le_of_rounds N hself a hcov (hlen ▸ hD j i)
    exact h1.trans (le_stepWord_joinUpdate N hself tail _ i)

end JoinExchange



/-! ## Instance 1: the definite Horn closure

Station `p` fires the rules with head `p`. The common fixed points above the seed are the
Horn models, and the fair endpoint is the least model of the S811 kernel.
-/

section Horn

open EvidenceClosure

variable {φ : Type*} [Fintype φ] [DecidableEq φ] (Γ : Finset (HornRule φ))

/-- Station `p` adds `p` when some rule with head `p` has its body satisfied. -/
def hornFire (p : φ) (X : Finset φ) : Finset φ :=
  if ∃ r ∈ Γ, r.head = p ∧ r.body ⊆ X then insert p X else X

omit [Fintype φ] in
theorem subset_hornFire (p : φ) (X : Finset φ) : X ⊆ hornFire Γ p X := by
  unfold hornFire
  split_ifs
  · exact Finset.subset_insert _ _
  · exact subset_rfl

omit [Fintype φ] in
theorem hornFire_mono (p : φ) : Monotone (hornFire Γ p) := by
  intro X Y hXY
  unfold hornFire
  split_ifs with hX hY hY
  · exact Finset.insert_subset_insert _ hXY
  · exact absurd (by obtain ⟨r, hr, hp, hb⟩ := hX; exact ⟨r, hr, hp, hb.trans hXY⟩) hY
  · exact hXY.trans (Finset.subset_insert _ _)
  · exact hXY

omit [Fintype φ] in
/-- The common fixed points of the station family are the closed sets of the rules. -/
theorem commonFixed_hornFire_iff {X : Finset φ} :
    CommonFixed (hornFire Γ) X ↔ ∀ r ∈ Γ, r.body ⊆ X → r.head ∈ X := by
  constructor
  · intro h r hr hb
    have := h r.head
    unfold hornFire at this
    rw [if_pos ⟨r, hr, rfl, hb⟩] at this
    exact this ▸ Finset.mem_insert_self _ _
  · intro h p
    unfold hornFire
    split_ifs with hp
    · obtain ⟨r, hr, rfl, hb⟩ := hp
      exact Finset.insert_eq_of_mem (h r hr hb)
    · rfl

/-- The least model is the least common fixed point above the seed. -/
theorem hornClosure_leastCommonFixed (X₀ : Finset φ) :
    LeastCommonFixed (hornFire Γ) X₀ (hornClosure Γ X₀) :=
  ⟨(commonFixed_hornFire_iff Γ).mpr (isHornModel_hornClosure Γ X₀).2,
    (isHornModel_hornClosure Γ X₀).1,
    fun _ hay hy => hornClosure_subset Γ X₀ ⟨hay, (commonFixed_hornFire_iff Γ).mp hy⟩⟩

/-- Every fair firing of heads from the seed stabilizes at the least Horn model. -/
theorem horn_fair_closure [Nonempty φ] (X₀ : Finset φ) :
    ∀ σ, Fair σ → Stabilizes (hornFire Γ) X₀ σ (hornClosure Γ X₀) := by
  obtain ⟨p, hp, hall⟩ := leastClosure_of_monotone X₀ (fun p X => subset_hornFire Γ p X)
    (hornFire_mono Γ)
  rw [(hornClosure_leastCommonFixed Γ X₀).unique hp]
  exact hall

end Horn

/-! ## Instance 2: the least closed floor of a fiber witness

The S820 floor round is a synchronous map on `P → Cut P`. Its local family lets each
station recompute its own row. The carrier is infinite; the unit count of any closed floor
is the potential. Every fair per-station schedule reaches the least closed floor.
-/

section Floor

open TwoPlaneRealizability

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Station `s` recomputes row `s` of the floor round. -/
def floorLocal (o : P) (E : List (Atom P)) (c : Config P) :
    P → (P → FrontierRealizability.Cut P) → (P → FrontierRealizability.Cut P) :=
  localOf (L := fun _ => FrontierRealizability.Cut P) (floorStep o E c)

theorem floorStep_monotone (o : P) (E : List (Atom P)) (c : Config P) :
    Monotone (floorStep o E c) :=
  fun _ _ h => floorStep_mono h

/-- A row table whose observer row is the delivery cut is raised by the round. -/
theorem le_floorStep {o : P} {E : List (Atom P)} {c : Config P}
    {Q : P → FrontierRealizability.Cut P} (hobs : Q o = c.delivered o) : Q ≤ floorStep o E c Q := by
  intro s a
  unfold floorStep
  split_ifs with hs
  · rw [hs, hobs]
  · exact (le_max_left _ _).trans (le_max_left _ _)

omit [Fintype P] in
theorem floorSeed_obs (o : P) (E : List (Atom P)) (c : Config P) :
    floorSeed o E c o = c.delivered o := by
  funext a; simp [floorSeed]

/-- Firing any word keeps the observer row. -/
theorem floorLocal_obs (o : P) (E : List (Atom P)) (c : Config P) (w : List P) :
    ∀ Q : P → FrontierRealizability.Cut P, Q o = c.delivered o →
      stepWord (floorLocal o E c) w Q o = c.delivered o := by
  induction w with
  | nil => intro Q h; simpa using h
  | cons s w ih =>
    intro Q h
    rw [stepWord_cons]
    apply ih
    by_cases hs : s = o
    · subst hs; simp [floorLocal, localOf, floorStep_obs]
    · simpa [floorLocal, localOf, Ne.symm hs] using h

theorem floorLocal_inflationary (o : P) (E : List (Atom P)) (c : Config P) :
    InflationaryOn (floorLocal o E c) (floorSeed o E c) := by
  intro Q hQ s t
  obtain ⟨w, rfl⟩ := hQ
  have hobs := floorLocal_obs o E c w _ (floorSeed_obs o E c)
  by_cases hst : t = s
  · subst hst
    simpa [floorLocal, localOf] using le_floorStep hobs t
  · simp [floorLocal, localOf, hst]

theorem floorLocal_cfpb (o : P) (E : List (Atom P)) (c : Config P) :
    CFPB (floorLocal o E c) (floorSeed o E c) :=
  CFPB.of_monotone _ (localOf_mono (floorStep_monotone o E c))

/-- A closed floor is a common fixed point of the local family. -/
theorem closedFloor_commonFixed {o : P} {E : List (Atom P)} {c : Config P}
    {Q : P → FrontierRealizability.Cut P} (hQ : ClosedFloor o E c Q) :
    CommonFixed (floorLocal o E c) Q :=
  commonFixed_localOf_iff.mpr
    (le_antisymm (fun s => floorStep_le_of_closedFloor hQ s) (le_floorStep hQ.observer_exact))

/-- The unit count of any closed floor is a potential for the local family. -/
theorem floorLocal_potential {o : P} {E : List (Atom P)} {c : Config P}
    {Q₀ : P → FrontierRealizability.Cut P} (hQ₀ : ClosedFloor o E c Q₀) :
    IsPotential (floorLocal o E c) (floorSeed o E c) units (units Q₀) where
  strict _ hQ s hne :=
    units_lt (fun t => floorLocal_inflationary o E c _ hQ s t) (Ne.symm hne)
  bound _ hQ :=
    units_mono (Reachable.le_of_cfpb (floorLocal_cfpb o E c)
      (fun s => floorSeed_le_of_closedFloor hQ₀ s) (closedFloor_commonFixed hQ₀) hQ)

theorem floorIter_le_of_fixed {o : P} {E : List (Atom P)} {c : Config P}
    {y : P → FrontierRealizability.Cut P} (hseed : floorSeed o E c ≤ y) (hy : floorStep o E c y = y) :
    ∀ n, floorIter o E c n ≤ y
  | 0 => hseed
  | n + 1 => fun s => ((floorStep_monotone o E c (floorIter_le_of_fixed hseed hy n)) s).trans_eq
      (congrFun hy s)

/-- The least closed floor of a fiber witness is the least common fixed point of the local
family above the seed. -/
theorem leastFloor_leastCommonFixed {o : P} {E : List (Atom P)} {tr : List (Act P)}
    (htr : tr ∈ Fib o E) :
    LeastCommonFixed (floorLocal o E (runOn (init P) tr)) (floorSeed o E (runOn (init P) tr))
      (leastFloor o E (runOn (init P) tr)) := by
  have hcl : ClosedFloor o E (runOn (init P) tr) (leastFloor o E (runOn (init P) tr)) :=
    leastFloor_closedFloor ⟨_, endpoint_closedFloor htr⟩
  refine ⟨closedFloor_commonFixed hcl, fun s => floorSeed_le_of_closedFloor hcl s, fun y hay hy => ?_⟩
  obtain ⟨n, _, hn⟩ := leastFloor_eq_floorIter htr
  rw [hn]
  exact floorIter_le_of_fixed hay (commonFixed_localOf_iff.mp hy) n

/-- Every fair per-station floor schedule stabilizes at the least closed floor. -/
theorem floor_fair_closure {o : P} {E : List (Atom P)} {tr : List (Act P)} (htr : tr ∈ Fib o E) :
    ∀ σ, Fair σ → Stabilizes (floorLocal o E (runOn (init P) tr))
      (floorSeed o E (runOn (init P) tr)) σ (leastFloor o E (runOn (init P) tr)) := by
  haveI : Nonempty P := ⟨o⟩
  obtain ⟨p, hp, hall⟩ := (cfpb_iff_leastClosure (floorLocal_inflationary o E _)
    (floorLocal_potential (endpoint_closedFloor htr))).mp (floorLocal_cfpb o E _)
  rw [(leastFloor_leastCommonFixed htr).unique hp]
  exact hall

/-- Any per-station word with as many coverage rounds as the witness delivery endpoint
has units ends at the least closed floor. -/
theorem floor_fixed_of_factorization {o : P} {E : List (Atom P)} {tr : List (Act P)}
    (htr : tr ∈ Fib o E) {w : List P}
    (hw : Factorization (units (runOn (init P) tr).delivered) w) :
    stepWord (floorLocal o E (runOn (init P) tr)) w (floorSeed o E (runOn (init P) tr)) =
      leastFloor o E (runOn (init P) tr) := by
  have hfix := (floorLocal_potential (endpoint_closedFloor htr)).fixed_of_factorization hw
  have hle := (leastFloor_leastCommonFixed htr).2.2 _
    ((floorLocal_inflationary o E _).le_stepWord (Reachable.refl _ _) w) hfix
  have hge := Reachable.le_of_cfpb (floorLocal_cfpb o E _)
    (leastFloor_leastCommonFixed htr).2.1 (leastFloor_leastCommonFixed htr).1 ⟨w, rfl⟩
  exact le_antisymm hge hle

end Floor

/-! ## Instance 3: the watermark over a frozen episode

Each station raises its report to a frozen table entry. The family is the degenerate join
exchange whose neighbourhood is the station itself with a constant partner. Its endpoint
is the seed joined with the table; the watermark is the meet of that endpoint. Without the
frozen table there is no finite action family, and the watermark is a readout.
-/

section Watermark

variable {L : Type*} [SemilatticeSup L] [DecidableEq ι]

/-- Station `i` raises its report to the table entry. -/
def raise (table : ι → L) (i : ι) (x : ι → L) : ι → L := Function.update x i (x i ⊔ table i)

theorem le_raise (table : ι → L) (i : ι) (x : ι → L) : x ≤ raise table i x := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [raise]
  · simp [raise, hj]

theorem raise_mono (table : ι → L) (i : ι) : Monotone (raise (ι := ι) table i) := by
  intro x y hxy j
  by_cases hj : j = i
  · subst hj; simpa [raise] using sup_le_sup_right (hxy j) _
  · simpa [raise, hj] using hxy j

theorem commonFixed_raise_iff {table x : ι → L} :
    CommonFixed (raise table) x ↔ table ≤ x := by
  constructor
  · intro h i
    have := congrFun (h i) i
    simp only [raise, Function.update_self] at this
    exact sup_eq_left.mp this
  · intro h i
    funext j
    by_cases hj : j = i
    · subst hj; simp [raise, sup_eq_left.mpr (h j)]
    · simp [raise, hj]

/-- The endpoint of the frozen episode is the seed joined with the table. -/
theorem raise_leastCommonFixed (table a : ι → L) :
    LeastCommonFixed (raise table) a (a ⊔ table) :=
  ⟨commonFixed_raise_iff.mpr le_sup_right, le_sup_left,
    fun _ hay hy => sup_le hay (commonFixed_raise_iff.mp hy)⟩

/-- Every fair report schedule over a frozen table stabilizes at the joined table; the
watermark of the episode is the meet of that endpoint. -/
theorem watermark_fair_closure [Finite L] [Fintype ι] [Nonempty ι] (table a : ι → L) :
    ∀ σ, Fair σ → Stabilizes (raise table) a σ (a ⊔ table) := by
  obtain ⟨p, hp, hall⟩ := leastClosure_of_monotone a (le_raise table) (raise_mono table)
  rw [(raise_leastCommonFixed table a).unique hp]
  exact hall

end Watermark


/-! ## Exhibits

Finite carriers decided at their own size. Each prices one refusal of the report.
-/

section Exhibits

/-- The separating pair: `A` copies the larger coordinate into the first, `B` sets the
second to `2`. Both are monotone, inflationary, and local. -/
def sepPair : Bool → Fin 3 × Fin 3 → Fin 3 × Fin 3
  | false, (a, b) => (max a b, b)
  | true, (a, _) => (a, 2)

/-- The pair does not commute at the seed. -/
theorem sepPair_not_commute : sepPair true (sepPair false (0, 1)) ≠ sepPair false (sepPair true (0, 1)) := by
  decide

/-- Every state is sent to `(2, 2)` by the word `B A`. -/
theorem sepPair_word (x : Fin 3 × Fin 3) : stepWord sepPair [true, false] x = (2, 2) := by
  revert x; decide

theorem sepPair_inflationary (i : Bool) (x : Fin 3 × Fin 3) : x ≤ sepPair i x := by
  revert i x; decide

/-- The pair is determinate: every fair schedule from `(0, 1)` reaches one state, by the
exact criterion, without commutation. -/
theorem sepPair_determinate : Determinate sepPair (0, 1) := by
  refine (determinate_iff_localConfluent (isPotential_of_finite fun x _ i => sepPair_inflationary i x)).mpr ?_
  intro x _ y z _ _
  exact ⟨(2, 2), sepPair_word y ▸ reduces_stepWord sepPair [true, false] y,
    sepPair_word z ▸ reduces_stepWord sepPair [true, false] z⟩

/-- The words `A B A` and `B A A` share the seed, the letters, and the endpoint, yet no
adjacent pair of `A B A` commutes at the state where it fires: there is no local swap. -/
theorem sepPair_no_swap :
    stepWord sepPair [false, true, false] (0, 1) = (2, 2) ∧
      stepWord sepPair [true, false, false] (0, 1) = (2, 2) ∧
      stepWord sepPair [false, true] (0, 1) ≠ stepWord sepPair [true, false] (0, 1) ∧
      stepWord sepPair [true, false] (1, 1) ≠ stepWord sepPair [false, true] (1, 1) := by
  decide

/-- A monotone automorphism of the Boolean square, with no inflationarity, cycles. -/
def swapPair : Unit → Bool × Bool → Bool × Bool
  | (), (a, b) => (b, a)

theorem swapPair_mono : Monotone (swapPair ()) := by
  intro x y; revert x y; decide

theorem swapPair_cycle :
    run swapPair (true, false) (fun _ => ()) 1 = (false, true) ∧
      run swapPair (true, false) (fun _ => ()) 2 = (true, false) := by
  decide

/-- Two monotone copy stations: the first fired station selects the fixed point. -/
def copyPair : Bool → Bool × Bool → Bool × Bool
  | false, (_, b) => (b, b)
  | true, (a, _) => (a, a)

theorem copyPair_mono (i : Bool) : Monotone (copyPair i) := by
  intro x y; revert i x y; decide

theorem copyPair_diverges :
    copyPair false (false, true) = (true, true) ∧ copyPair true (false, true) = (false, false) ∧
      CommonFixed copyPair (true, true) ∧ CommonFixed copyPair (false, false) := by
  decide

/-- Two stations over the powerset of two atoms, fully connected, each admitting only the
neighbour's matching atom. -/
def hetPair : Fin 2 → (Fin 2 → Finset (Fin 2)) → Fin 2 → Finset (Fin 2)
  | 0, x => Function.update x 0 (x 0 ∪ (x 1 ∩ {0}))
  | 1, x => Function.update x 1 (x 1 ∪ (x 0 ∩ {1}))

/-- The seed `({0}, {1})` is a common fixed point with incomparable coordinates. -/
theorem hetPair_incomparable :
    CommonFixed hetPair ![{0}, {1}] ∧
      ¬(![({0} : Finset (Fin 2)), {1}] 0 ⊆ ![({0} : Finset (Fin 2)), {1}] 1) ∧
      ¬(![({0} : Finset (Fin 2)), {1}] 1 ⊆ ![({0} : Finset (Fin 2)), {1}] 0) := by
  decide

/-- Some three indices carry pairwise incomparable values. -/
def HasAntichainThree {n : ℕ} (x : Fin n → Finset (Fin 3)) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    ¬x i ⊆ x j ∧ ¬x j ⊆ x i ∧ ¬x j ⊆ x k ∧ ¬x k ⊆ x j ∧ ¬x i ⊆ x k ∧ ¬x k ⊆ x i

instance {n : ℕ} (x : Fin n → Finset (Fin 3)) : Decidable (HasAntichainThree x) :=
  decidable_of_iff (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    ¬x i ⊆ x j ∧ ¬x j ⊆ x i ∧ ¬x j ⊆ x k ∧ ¬x k ⊆ x j ∧ ¬x i ⊆ x k ∧ ¬x k ⊆ x i) Iff.rfl

/-- The width carrier on the path `0 - 1 - 2 - 3`. -/
def pathN : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 1, 2}
  | 2 => {1, 2, 3}
  | 3 => {2, 3}

theorem pathN_self : ∀ i, i ∈ pathN i := by decide

def widthSeed : Fin 4 → Finset (Fin 3) := ![{0}, {1}, {0, 2}, {1, 2}]

/-- One uniform join step on a connected symmetric path raises the width from two to
three. -/
theorem width_increases :
    ¬HasAntichainThree widthSeed ∧
      HasAntichainThree (joinUpdate pathN pathN_self 0 widthSeed) := by
  decide

/-- The identity station beside a capped incrementer. -/
def delayPair (h : ℕ) : Bool → ℕ → ℕ
  | false, x => x
  | true, x => min h (x + 1)

/-- One coverage round: `M + 1` idle firings, then the incrementer. -/
def delayRound (M : ℕ) : List Bool := List.replicate (M + 1) false ++ [true]

theorem delayRound_covers (M : ℕ) : Covers (delayRound M) := by
  intro i; cases i <;> simp [delayRound]

theorem stepWord_replicate_false (h M : ℕ) (x : ℕ) :
    stepWord (delayPair h) (List.replicate M false) x = x := by
  induction M with
  | zero => rfl
  | succ M ih => simpa [List.replicate_succ, delayPair] using ih

/-- After `k` rounds of any idle length the counter reads `min h k`: exactly `h` rounds
and `h` strict steps, at raw length `k (M + 2)`, which fairness never bounds. -/
theorem raw_delay (h M k : ℕ) :
    stepWord (delayPair h) (List.replicate k (delayRound M)).flatten 0 = min h k ∧
      (List.replicate k (delayRound M)).flatten.length = k * (M + 2) := by
  constructor
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.flatten_append, stepWord_append, ih, List.flatten_singleton,
        delayRound, stepWord_append, stepWord_replicate_false]
      simp [delayPair]
      omega
  · simp [delayRound]

/-- A seed-local inflationary action that is not monotone yet closes deterministically:
the chain `0 < 1 < 2 < 3`, seed `1`, action `0 ↦ 3, 1 ↦ 2, 2 ↦ 2, 3 ↦ 3`. -/
def bump : Unit → Fin 4 → Fin 4
  | (), 0 => 3
  | (), 1 => 2
  | (), 2 => 2
  | (), 3 => 3

theorem bump_not_monotone : ¬Monotone (bump ()) := by
  intro h
  have := h (show (0 : Fin 4) ≤ 1 by decide)
  revert this; decide

theorem bump_inflationary (x : Fin 4) : x ≤ bump () x := by revert x; decide

/-- From seed `1`, every schedule holds `2` from the first step on. -/
theorem bump_closure (σ : ℕ → Unit) (t : ℕ) : run bump 1 σ (t + 1) = 2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, ih]; rfl

end Exhibits


/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FairClosure.stepWord_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stepWord_append

/-- info: 'MinervaOrder.FairClosure.Reachable.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reachable.refl

/-- info: 'MinervaOrder.FairClosure.Reachable.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reachable.step

/-- info: 'MinervaOrder.FairClosure.Reachable.word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reachable.word

/-- info: 'MinervaOrder.FairClosure.run_eq_stepWord_played' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.run_eq_stepWord_played

/-- info: 'MinervaOrder.FairClosure.reachable_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.reachable_run

/-- info: 'MinervaOrder.FairClosure.CommonFixed.stepWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CommonFixed.stepWord

/-- info: 'MinervaOrder.FairClosure.CommonFixed.stabilizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CommonFixed.stabilizes

/-- info: 'MinervaOrder.FairClosure.prepend_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.prepend_lt

/-- info: 'MinervaOrder.FairClosure.prepend_ge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.prepend_ge

/-- info: 'MinervaOrder.FairClosure.played_prepend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.played_prepend

/-- info: 'MinervaOrder.FairClosure.run_prepend_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.run_prepend_length

/-- info: 'MinervaOrder.FairClosure.run_prepend_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.run_prepend_add

/-- info: 'MinervaOrder.FairClosure.fair_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.fair_prepend

/-- info: 'MinervaOrder.FairClosure.stabilizes_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stabilizes_prepend

/-- info: 'MinervaOrder.FairClosure.stabilizes_of_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stabilizes_of_prepend

/-- info: 'MinervaOrder.FairClosure.exists_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.exists_fair

/-- info: 'MinervaOrder.FairClosure.commonFixed_of_stabilizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.commonFixed_of_stabilizes

/-- info: 'MinervaOrder.FairClosure.InflationaryOn.le_stepWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.InflationaryOn.le_stepWord

/-- info: 'MinervaOrder.FairClosure.InflationaryOn.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.InflationaryOn.run_mono

/-- info: 'MinervaOrder.FairClosure.IsPotential.le_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.le_step

/-- info: 'MinervaOrder.FairClosure.IsPotential.le_stepWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.le_stepWord

/-- info: 'MinervaOrder.FairClosure.IsPotential.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.run_mono

/-- info: 'MinervaOrder.FairClosure.exists_stable_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.exists_stable_of_bounded

/-- info: 'MinervaOrder.FairClosure.IsPotential.fair_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.fair_stabilizes

/-- info: 'MinervaOrder.FairClosure.isPotential_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.isPotential_of_finite

/-- info: 'MinervaOrder.FairClosure.run_le_of_barrier' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.run_le_of_barrier

/-- info: 'MinervaOrder.FairClosure.LeastCommonFixed.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.LeastCommonFixed.unique

/-- info: 'MinervaOrder.FairClosure.CFPB.stabilizes_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CFPB.stabilizes_least

/-- info: 'MinervaOrder.FairClosure.cfpb_iff_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.cfpb_iff_leastClosure

/-- info: 'MinervaOrder.FairClosure.Reachable.le_of_cfpb' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reachable.le_of_cfpb

/-- info: 'MinervaOrder.FairClosure.CFPB.of_monotone' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CFPB.of_monotone

/-- info: 'MinervaOrder.FairClosure.leastClosure_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.leastClosure_of_monotone

/-- info: 'MinervaOrder.FairClosure.Step.reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Step.reachable

/-- info: 'MinervaOrder.FairClosure.Reduces.reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reduces.reachable

/-- info: 'MinervaOrder.FairClosure.reduces_stepWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.reduces_stepWord

/-- info: 'MinervaOrder.FairClosure.CommonFixed.reduces_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CommonFixed.reduces_eq

/-- info: 'MinervaOrder.FairClosure.Reduces.potential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Reduces.potential_le

/-- info: 'MinervaOrder.FairClosure.ConfluentOn.of_localConfluentOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.ConfluentOn.of_localConfluentOn

/-- info: 'MinervaOrder.FairClosure.reduces_of_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.reduces_of_stabilizes

/-- info: 'MinervaOrder.FairClosure.determinate_iff_localConfluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.determinate_iff_localConfluent

/-- info: 'MinervaOrder.FairClosure.stepWord_flatten' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stepWord_flatten

/-- info: 'MinervaOrder.FairClosure.IsPotential.lt_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.lt_of_covers

/-- info: 'MinervaOrder.FairClosure.IsPotential.fixed_of_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.fixed_of_factorization

/-- info: 'MinervaOrder.FairClosure.played_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.played_length

/-- info: 'MinervaOrder.FairClosure.played_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.played_getElem

/-- info: 'MinervaOrder.FairClosure.played_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.played_take

/-- info: 'MinervaOrder.FairClosure.played_eq_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.played_eq_append

/-- info: 'MinervaOrder.FairClosure.mem_drop_played' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.mem_drop_played

/-- info: 'MinervaOrder.FairClosure.Fair.exists_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Fair.exists_covers

/-- info: 'MinervaOrder.FairClosure.Fair.factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Fair.factorization

/--
info: 'MinervaOrder.FairClosure.IsPotential.fair_fixed_within_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.IsPotential.fair_fixed_within_rounds

/-- info: 'MinervaOrder.FairClosure.coordPotential_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.coordPotential_strictMono

/-- info: 'MinervaOrder.FairClosure.commonFixed_localOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.commonFixed_localOf_iff

/-- info: 'MinervaOrder.FairClosure.localOf_inflationary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.localOf_inflationary

/-- info: 'MinervaOrder.FairClosure.localOf_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.localOf_mono

/-- info: 'MinervaOrder.FairClosure.leastCommonFixed_localOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.leastCommonFixed_localOf

/-- info: 'MinervaOrder.FairClosure.local_endpoint_eq_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.local_endpoint_eq_sync

/-- info: 'MinervaOrder.FairClosure.LeastCommonFixed.self' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.LeastCommonFixed.self

/-- info: 'MinervaOrder.FairClosure.allSeeds_diagonal_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.allSeeds_diagonal_iff

/-- info: 'MinervaOrder.FairClosure.allSeeds_chain_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.allSeeds_chain_iff

/-- info: 'MinervaOrder.FairClosure.Within.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Within.mono

/-- info: 'MinervaOrder.FairClosure.Within.anc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Within.anc

/-- info: 'MinervaOrder.FairClosure.Anc.within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Anc.within

/-- info: 'MinervaOrder.FairClosure.stronglyConnected_iff_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stronglyConnected_iff_diameter

/-- info: 'MinervaOrder.FairClosure.joinUpdate_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.joinUpdate_apply_self

/-- info: 'MinervaOrder.FairClosure.joinUpdate_apply_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.joinUpdate_apply_ne

/-- info: 'MinervaOrder.FairClosure.le_joinUpdate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.le_joinUpdate

/-- info: 'MinervaOrder.FairClosure.joinUpdate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.joinUpdate_mono

/-- info: 'MinervaOrder.FairClosure.le_stepWord_joinUpdate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.le_stepWord_joinUpdate

/-- info: 'MinervaOrder.FairClosure.CommonFixed.edge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CommonFixed.edge_le

/-- info: 'MinervaOrder.FairClosure.CommonFixed.anc_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.CommonFixed.anc_le

/-- info: 'MinervaOrder.FairClosure.commonFixed_joinUpdate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.commonFixed_joinUpdate_iff

/-- info: 'MinervaOrder.FairClosure.self_mem_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.self_mem_ancestors

/-- info: 'MinervaOrder.FairClosure.mem_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.mem_ancestors

/-- info: 'MinervaOrder.FairClosure.le_ancJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.le_ancJoin

/-- info: 'MinervaOrder.FairClosure.ancJoin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.ancJoin_le

/-- info: 'MinervaOrder.FairClosure.ancJoin_leastCommonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.ancJoin_leastCommonFixed

/-- info: 'MinervaOrder.FairClosure.joinExchange_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.joinExchange_endpoint

/-- info: 'MinervaOrder.FairClosure.agree_iff_stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.agree_iff_stronglyConnected

/-- info: 'MinervaOrder.FairClosure.covers_absorbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.covers_absorbs

/-- info: 'MinervaOrder.FairClosure.within_le_of_rounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.within_le_of_rounds

/-- info: 'MinervaOrder.FairClosure.stepWord_le_of_commonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stepWord_le_of_commonFixed

/-- info: 'MinervaOrder.FairClosure.joinExchange_diagonal_of_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.joinExchange_diagonal_of_diameter

/-- info: 'MinervaOrder.FairClosure.subset_hornFire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.subset_hornFire

/-- info: 'MinervaOrder.FairClosure.hornFire_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.hornFire_mono

/-- info: 'MinervaOrder.FairClosure.commonFixed_hornFire_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.commonFixed_hornFire_iff

/-- info: 'MinervaOrder.FairClosure.hornClosure_leastCommonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.hornClosure_leastCommonFixed

/-- info: 'MinervaOrder.FairClosure.horn_fair_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.horn_fair_closure

/-- info: 'MinervaOrder.FairClosure.floorStep_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorStep_monotone

/-- info: 'MinervaOrder.FairClosure.le_floorStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.le_floorStep

/-- info: 'MinervaOrder.FairClosure.floorSeed_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorSeed_obs

/-- info: 'MinervaOrder.FairClosure.floorLocal_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorLocal_obs

/-- info: 'MinervaOrder.FairClosure.floorLocal_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorLocal_inflationary

/-- info: 'MinervaOrder.FairClosure.floorLocal_cfpb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorLocal_cfpb

/-- info: 'MinervaOrder.FairClosure.closedFloor_commonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.closedFloor_commonFixed

/-- info: 'MinervaOrder.FairClosure.floorLocal_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorLocal_potential

/-- info: 'MinervaOrder.FairClosure.floorIter_le_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floorIter_le_of_fixed

/-- info: 'MinervaOrder.FairClosure.leastFloor_leastCommonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.leastFloor_leastCommonFixed

/-- info: 'MinervaOrder.FairClosure.floor_fair_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floor_fair_closure

/-- info: 'MinervaOrder.FairClosure.floor_fixed_of_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.floor_fixed_of_factorization

/-- info: 'MinervaOrder.FairClosure.le_raise' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.le_raise

/-- info: 'MinervaOrder.FairClosure.raise_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.raise_mono

/-- info: 'MinervaOrder.FairClosure.commonFixed_raise_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.commonFixed_raise_iff

/-- info: 'MinervaOrder.FairClosure.raise_leastCommonFixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.raise_leastCommonFixed

/-- info: 'MinervaOrder.FairClosure.watermark_fair_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.watermark_fair_closure

/-- info: 'MinervaOrder.FairClosure.sepPair_not_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.sepPair_not_commute

/-- info: 'MinervaOrder.FairClosure.sepPair_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.sepPair_word

/-- info: 'MinervaOrder.FairClosure.sepPair_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.sepPair_inflationary

/-- info: 'MinervaOrder.FairClosure.sepPair_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.sepPair_determinate

/-- info: 'MinervaOrder.FairClosure.sepPair_no_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.sepPair_no_swap

/-- info: 'MinervaOrder.FairClosure.swapPair_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.swapPair_mono

/-- info: 'MinervaOrder.FairClosure.swapPair_cycle' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.swapPair_cycle

/-- info: 'MinervaOrder.FairClosure.copyPair_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.copyPair_mono

/-- info: 'MinervaOrder.FairClosure.copyPair_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.copyPair_diverges

/-- info: 'MinervaOrder.FairClosure.hetPair_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.hetPair_incomparable

/-- info: 'MinervaOrder.FairClosure.pathN_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.pathN_self

/-- info: 'MinervaOrder.FairClosure.width_increases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.width_increases

/-- info: 'MinervaOrder.FairClosure.delayRound_covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.delayRound_covers

/-- info: 'MinervaOrder.FairClosure.stepWord_replicate_false' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.stepWord_replicate_false

/-- info: 'MinervaOrder.FairClosure.raw_delay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.raw_delay

/-- info: 'MinervaOrder.FairClosure.bump_not_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.bump_not_monotone

/-- info: 'MinervaOrder.FairClosure.bump_inflationary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.bump_inflationary

/-- info: 'MinervaOrder.FairClosure.bump_closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.bump_closure

end MinervaOrder.FairClosure

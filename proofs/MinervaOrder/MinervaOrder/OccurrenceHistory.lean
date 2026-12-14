import MinervaOrder.SpineReduction
import MinervaOrder.SpineInstances
import MinervaOrder.SignedEnvelope
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset

/-!
# Scoped opportunity histories

A fixed invocation owns its network, seed, and increment identities. Histories
retain exactly the current state and cumulative offer/loss facts. First offers
are observable even when no inhibition occurs. Legal extensions remain the
existing strict unit steps; ledger equality alone never invents an edge.
-/

namespace MinervaOrder.OccurrenceHistory

open SignedEnvelope Spine

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

structure Context (h : ι → ℕ) where
  invocation : ℕ
  network : Net h
  seed : Box h

/-- The context index prevents transport between unrelated invocations. -/
structure Increment (C : Context h) where
  coordinate : ι
  level : Fin (h coordinate + 1)
  after_seed : C.seed.1 coordinate < level.val
  deriving DecidableEq

instance [Fintype ι] (C : Context h) : Fintype (Increment C) :=
  Fintype.ofEquiv (Σ i, {k : Fin (h i + 1) // C.seed.1 i < k.val})
    { toFun := fun e => ⟨e.1, e.2.1, e.2.2⟩
      invFun := fun e => ⟨e.coordinate, e.level, e.after_seed⟩
      left_inv := by rintro ⟨i, k, hk⟩; rfl
      right_inv := by rintro ⟨i, k, hk⟩; rfl }

abbrev State (C : Context h) := {s : Box h // C.seed ≤ s}

def seed (C : Context h) : State C := ⟨C.seed, le_rfl⟩

def next (C : Context h) (s : State C) (i : ι) (hi : Enabled C.network s.1 i) :
    Increment C :=
  ⟨i, ⟨s.1.1 i + 1, by have := hi.lt_height; omega⟩,
    lt_of_le_of_lt (s.2 i) (Nat.lt_succ_self _)⟩

def advance (C : Context h) (s : State C) (i : ι) : State C :=
  ⟨unit C.network i s.1, s.2.trans (le_unit _ _ _)⟩

def Available (C : Context h) (s : State C) (e : Increment C) : Prop :=
  Enabled C.network s.1 e.coordinate ∧ e.level.val = s.1.1 e.coordinate + 1

instance (C : Context h) (s : State C) (e : Increment C) : Decidable (Available C s e) :=
  inferInstanceAs (Decidable (_ ∧ _))

def available [Fintype ι] (C : Context h) (s : State C) : Finset (Increment C) :=
  Finset.univ.filter (Available C s)

/-- Tokens refine coordinate labels without adding provenance-only steps. -/
def system (C : Context h) : LTS (State C) (Increment C) :=
  ⟨fun s e t => Available C s e ∧ advance C s e.coordinate = t⟩

theorem step_project {C : Context h} {s t : State C} {e : Increment C}
    (hs : (system C).step s e t) :
    (Spine.FairClosure.strict (unit C.network)).step s.1 e.coordinate t.1 := by
  exact ⟨(unit_ne_iff _ _ _).mpr hs.1.1, congrArg Subtype.val hs.2⟩

theorem step_lift {C : Context h} (s : State C) {i : ι} {t : Box h}
    (hs : (Spine.FairClosure.strict (unit C.network)).step s.1 i t) :
    ∃ e : Increment C, ∃ u : State C,
      e.coordinate = i ∧ u.1 = t ∧ (system C).step s e u := by
  have hi := (unit_ne_iff _ _ _).mp hs.1
  exact ⟨next C s i hi, advance C s i, rfl, hs.2, ⟨hi, rfl⟩, rfl⟩

theorem step_mono {C : Context h} {s t : State C} {e : Increment C}
    (hs : (system C).step s e t) : s ≤ t := by
  rw [← hs.2]
  exact le_unit _ _ _

theorem step_level {C : Context h} {s t : State C} {e : Increment C}
    (hs : (system C).step s e t) : t.1.1 e.coordinate = e.level.val := by
  rw [← hs.2]
  dsimp [advance]
  rw [unit_of_enabled hs.1.1]
  simpa [fire] using hs.1.2.symm

theorem step_ne {C : Context h} {s t : State C} {e : Increment C}
    (hs : (system C).step s e t) : s ≠ t := by
  intro heq
  have hl := step_level hs
  have hn := hs.1.2
  rw [← heq] at hl
  omega

theorem path_project {C : Context h} {s t : State C} {w : List (Increment C)}
    (hw : (system C).Path w s t) :
    (Spine.FairClosure.strict (unit C.network)).Path
      (w.map Increment.coordinate) s.1 t.1 := by
  induction hw with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (step_project hs) ih

theorem path_lift {C : Context h} (s : State C) {t : Box h} {w : List ι}
    (hw : (Spine.FairClosure.strict (unit C.network)).Path w s.1 t) :
    ∃ v : List (Increment C), ∃ u : State C,
      v.map Increment.coordinate = w ∧ u.1 = t ∧ (system C).Path v s u := by
  generalize heq : s.1 = x at hw
  induction hw generalizing s with
  | nil x => exact ⟨[], s, rfl, heq, .nil _⟩
  | cons hs _ ih =>
    obtain ⟨e, u, hi, hu, he⟩ := step_lift s (heq ▸ hs)
    obtain ⟨v, z, hv, hz, hp⟩ := ih u hu
    exact ⟨e :: v, z, by simp [hi, hv], hz, .cons he hp⟩

theorem terminal_iff (C : Context h) (s : State C) :
    (system C).Terminal s ↔ (Spine.FairClosure.strict (unit C.network)).Terminal s.1 := by
  constructor
  · intro ht i t hs
    obtain ⟨e, u, _, _, hu⟩ := step_lift s hs
    exact ht e u hu
  · intro ht e t hs
    exact ht e.coordinate t.1 (step_project hs)

theorem path_mono {C : Context h} {s t : State C} {w : List (Increment C)}
    (hw : (system C).Path w s t) : s ≤ t := by
  induction hw with
  | nil => exact le_rfl
  | cons hs _ ih => exact (step_mono hs).trans ih

variable [Fintype ι]

inductive Fact (C : Context h)
  | offer (increment : Increment C) (boundary : Option (Increment C))
  | lost (increment : Increment C) (boundary : Increment C)
  deriving DecidableEq

instance (C : Context h) : Finite (Fact C) :=
  Finite.of_injective
    (fun f : Fact C => match f with
      | .offer u b => Sum.inl (u, b)
      | .lost u b => Sum.inr (u, b))
    (by intro f g heq; cases f <;> cases g <;> simp_all)

abbrev Ledger (C : Context h) := Finset (Fact C)

def initialLedger (C : Context h) : Ledger C :=
  (available C (seed C)).image fun e => .offer e none

/-- Consuming the selected occurrence is not inhibition. -/
def delta (C : Context h) (s : State C) (e : Increment C) (t : State C) : Ledger C :=
  (((available C s \ available C t).erase e).image fun u => .lost u e) ∪
    ((available C t \ available C s).image fun u => .offer u (some e))

theorem consumption_not_loss (C : Context h) (s t : State C) (e : Increment C) :
    .lost e e ∉ delta C s e t := by
  simp [delta]

def update (C : Context h) (L : Ledger C) (s : State C) (e : Increment C)
    (t : State C) : Ledger C := L ∪ delta C s e t

def observed (C : Context h) : LTS (State C × Ledger C) (Increment C) :=
  (system C).withMonitor (update C)

def initial (C : Context h) : State C × Ledger C := (seed C, initialLedger C)

/-- Replay rejects the first illegal strict occurrence; it never inserts a stutter. -/
def replay (C : Context h) : List (Increment C) → State C × Ledger C →
    Option (State C × Ledger C)
  | [], q => some q
  | e :: w, q =>
    if Available C q.1 e then
      let t := advance C q.1 e.coordinate
      replay C w (t, update C q.2 q.1 e t)
    else none

theorem replay_iff {C : Context h} (w : List (Increment C)) (p q : State C × Ledger C) :
    replay C w p = some q ↔ (observed C).Path w p q := by
  induction w generalizing p with
  | nil => simp [replay, LTS.Path.nil_iff]
  | cons e w ih =>
    by_cases he : Available C p.1 e
    · simp only [replay, if_pos he, ih, LTS.Path.cons_iff]
      constructor
      · intro hw
        exact ⟨_, ⟨⟨he, rfl⟩, rfl⟩, hw⟩
      · rintro ⟨r, ⟨⟨_, hs⟩, hL⟩, hw⟩
        have hr : r = (advance C p.1 e.coordinate,
            update C p.2 p.1 e (advance C p.1 e.coordinate)) :=
          Prod.ext hs.symm (by simpa only [hs] using hL)
        simpa only [hr] using hw
    · simp only [replay, if_neg he, reduceCtorEq, false_iff, LTS.Path.cons_iff]
      rintro ⟨r, hs, _⟩
      exact he hs.1.1

theorem observed_path_deterministic {C : Context h} {w : List (Increment C)}
    {p q r : State C × Ledger C}
    (hq : (observed C).Path w p q) (hr : (observed C).Path w p r) : q = r :=
  Option.some.inj (((replay_iff w p q).mpr hq).symm.trans ((replay_iff w p r).mpr hr))

/-- Syntactic ledgers become histories only through legal execution from the seed. -/
def History (C : Context h) := {q : State C × Ledger C // (observed C).Reach (initial C) q}

instance (C : Context h) : Finite (History C) := by
  haveI : Finite (State C) := inferInstance
  letI : Fintype (Fact C) := Fintype.ofFinite _
  haveI : Finite (Ledger C) := inferInstance
  exact Finite.of_injective (fun q : History C => q.1) Subtype.val_injective

namespace History

variable {C : Context h}

def start (C : Context h) : History C := ⟨initial C, LTS.Reach.refl _ _⟩

def state (q : History C) : State C := q.1.1

def ledger (q : History C) : Ledger C := q.1.2

def extend (q : History C) (e : Increment C) (t : State C)
    (hs : (system C).step q.state e t) : History C :=
  ⟨(t, update C q.ledger q.state e t), q.2.tail ⟨hs, rfl⟩⟩

def transition (C : Context h) : LTS (History C) (Increment C) :=
  ⟨fun p e q => (observed C).step p.1 e q.1⟩

theorem observed_projection : Bisimulation (transition C) (observed C) (fun q r => q.1 = r) := by
  constructor
  · rintro q _ rfl e r hs
    exact ⟨r.1, hs, rfl⟩
  · rintro _ q rfl e r hs
    exact ⟨⟨r, q.2.tail hs⟩, hs, rfl⟩

theorem start_reach (q : History C) : (transition C).Reach (start C) q := by
  obtain ⟨r, hr, heq⟩ := observed_projection.2.reach
    (show (start C).1 = initial C from rfl) q.2
  exact Subtype.ext heq ▸ hr

theorem projection : Bisimulation (transition C) (system C) (fun q s => q.state = s) := by
  constructor
  · rintro q s rfl e r hs
    exact ⟨r.state, hs.1, rfl⟩
  · rintro s q rfl e t hs
    exact ⟨q.extend e t hs, ⟨hs, rfl⟩, rfl⟩

theorem terminal_iff (q : History C) :
    (transition C).Terminal q ↔ (system C).Terminal q.state :=
  projection.terminal_iff rfl

theorem continuation_lift (q : History C) {w : List (Increment C)} {t : State C}
    (hw : (system C).Path w q.state t) :
    ∃ r : History C, (transition C).Path w q r ∧ r.state = t :=
  projection.2.path rfl hw

theorem physical_continuation (q : History C) {w : List ι} {t : Box h}
    (hw : (Spine.FairClosure.strict (unit C.network)).Path w q.state.1 t) :
    ∃ v : List (Increment C), ∃ r : History C,
      v.map Increment.coordinate = w ∧ r.state.1 = t ∧ (transition C).Path v q r := by
  obtain ⟨v, u, hv, hu, hp⟩ := path_lift q.state hw
  obtain ⟨r, hr, hs⟩ := q.continuation_lift hp
  exact ⟨v, r, hv, (congrArg Subtype.val hs).trans hu, hr⟩

theorem outcomes_eq (q : History C) {O : Type*} (observe : State C → O) :
    (transition C).outcomes (fun r => observe r.state) q =
      (system C).outcomes observe q.state := by
  ext o
  constructor
  · rintro ⟨r, hr, ht, ho⟩
    obtain ⟨t, hp, hs⟩ := projection.1.reach (show q.state = q.state from rfl) hr
    exact ⟨t, hp, hs ▸ (r.terminal_iff.mp ht), hs ▸ ho⟩
  · rintro ⟨t, ht, hterm, ho⟩
    obtain ⟨r, hr, hs⟩ := projection.2.reach (show q.state = q.state from rfl) ht
    have hs' : r.state = t := hs
    exact ⟨r, hr, r.terminal_iff.mpr (hs' ▸ hterm), by simpa only [hs'] using ho⟩

theorem modal_iff (q : History C) (φ : Spine.Formula (Increment C)) :
    Spine.Sat (transition C) q φ ↔ Spine.Sat (system C) q.state φ :=
  projection.sat_iff rfl φ

/-- Erasing serials changes labels only; every original occurrence edge remains. -/
def physical (C : Context h) : LTS (History C) ι :=
  ⟨fun p i q => ∃ e : Increment C, e.coordinate = i ∧ (transition C).step p e q⟩

theorem physical_projection : Bisimulation (physical C)
    (Spine.FairClosure.strict (unit C.network)) (fun q s => q.state.1 = s) := by
  constructor
  · rintro q s rfl i r ⟨e, rfl, hs⟩
    exact ⟨r.state.1, step_project hs.1, rfl⟩
  · rintro s q rfl i t hs
    obtain ⟨e, u, hi, hu, hp⟩ := step_lift q.state hs
    exact ⟨q.extend e u hp, ⟨e, hi, ⟨hp, rfl⟩⟩, hu⟩

theorem physical_modal_iff (q : History C) (φ : Spine.Formula ι) :
    Spine.Sat (physical C) q φ ↔
      Spine.Sat (Spine.FairClosure.strict (unit C.network)) q.state.1 φ :=
  physical_projection.sat_iff rfl φ

theorem ext {p q : History C} (hs : p.state = q.state) (hL : p.ledger = q.ledger) : p = q :=
  Subtype.ext (Prod.ext hs hL)

end History

/-- An occurrence realization retains its source history and a legal increment. -/
structure Realization (C : Context h) where
  source : History C
  increment : Increment C
  enabled : Available C source.state increment

def Realization.target {C : Context h} (r : Realization C) : History C :=
  r.source.extend r.increment (advance C r.source.state r.increment.coordinate) ⟨r.enabled, rfl⟩

def committed (C : Context h) (s : State C) : Finset (Increment C) :=
  Finset.univ.filter fun e => e.level.val ≤ s.1.1 e.coordinate

omit [DecidableEq ι] in
theorem committed_mono {C : Context h} {s t : State C} (hst : s ≤ t) :
    committed C s ⊆ committed C t := by
  intro e he
  simp only [committed, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.trans (hst e.coordinate)

theorem commitment_fresh {C : Context h} {s t : State C} {e : Increment C}
    (hs : (system C).step s e t) : e ∉ committed C s ∧ e ∈ committed C t := by
  simp only [committed, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by have := hs.1.2; omega, (step_level hs).symm.le⟩

theorem path_commitments {C : Context h} {s t : State C} {w : List (Increment C)}
    (hw : (system C).Path w s t) :
    ∀ e ∈ w, e ∉ committed C s ∧ e ∈ committed C t := by
  induction hw with
  | nil => simp
  | @cons a s u t w hs hp ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨hno, hyes⟩ := commitment_fresh hs
      exact ⟨hno, committed_mono (path_mono hp) hyes⟩
    · obtain ⟨hno, hyes⟩ := ih e he
      exact ⟨fun h => hno (committed_mono (step_mono hs) h), hyes⟩

theorem path_unique_occurrences {C : Context h} {s t : State C} {w : List (Increment C)}
    (hw : (system C).Path w s t) : w.Nodup := by
  induction hw with
  | nil => exact List.nodup_nil
  | cons hs hp ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro he
    exact (path_commitments hp _ he).1 (commitment_fresh hs).2

/-- Finite heights bound occurrences, independently of normal-form evidence. -/
theorem path_length_bound {C : Context h} {s t : State C} {w : List (Increment C)}
    (hw : (system C).Path w s t) : w.length ≤ Fintype.card (Increment C) :=
  (path_unique_occurrences hw).length_le_card

omit [DecidableEq ι] in
theorem committed_subset_iff {C : Context h} (s t : State C) :
    committed C s ⊆ committed C t ↔ s ≤ t := by
  constructor
  · intro hs i
    by_contra hn
    have hlt : t.1.1 i < s.1.1 i := Nat.lt_of_not_ge hn
    let e : Increment C := ⟨i, ⟨s.1.1 i, Nat.lt_succ_of_le (s.1.2 i)⟩,
      lt_of_le_of_lt (t.2 i) hlt⟩
    have he : e ∈ committed C s := by simp [committed, e]
    have ht := hs he
    simp only [committed, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact (not_le_of_gt hlt) ht
  · exact committed_mono

def clock (C : Context h) (q : State C × Ledger C) : Finset (Increment C) × Ledger C :=
  (committed C q.1, q.2)

theorem clock_strict {C : Context h} {p q : State C × Ledger C} {e : Increment C}
    (hs : (observed C).step p e q) : clock C p < clock C q := by
  refine lt_of_le_of_ne ?_ ?_
  · exact ⟨committed_mono (step_mono hs.1), hs.2 ▸ Finset.subset_union_left⟩
  · intro heq
    have hcomm : committed C p.1 = committed C q.1 := congrArg Prod.fst heq
    obtain ⟨hno, hyes⟩ := commitment_fresh hs.1
    exact hno (hcomm ▸ hyes)

omit [DecidableEq ι] in
theorem clock_injective (C : Context h) : Function.Injective (clock C) := by
  intro p q heq
  have hstate : p.1 = q.1 := le_antisymm
    ((committed_subset_iff p.1 q.1).mp (congrArg Prod.fst heq).le)
    ((committed_subset_iff q.1 p.1).mp (congrArg Prod.fst heq).ge)
  have hledger : p.2 = q.2 := congrArg (fun z : Finset (Increment C) × Ledger C => z.2) heq
  exact Prod.ext hstate hledger

theorem clock_path_mono {C : Context h} {p q : State C × Ledger C}
    {w : List (Increment C)} (hw : (observed C).Path w p q) : clock C p ≤ clock C q := by
  induction hw with
  | nil => exact le_rfl
  | cons hs _ ih => exact (clock_strict hs).le.trans ih

/-- Reachability and information inclusion remain different relations. -/
theorem history_reach_antisymm {C : Context h} {p q : History C}
    (hpq : (History.transition C).Reach p q) (hqp : (History.transition C).Reach q p) : p = q := by
  have lift {p q : History C} (hp : (History.transition C).Reach p q) :
      (observed C).Reach p.1 q.1 := by
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact LTS.Reach.refl _ _
    | head hs _ ih => exact ih.head hs.choose_spec
  obtain ⟨v, hv⟩ := (LTS.reach_iff_path _).mp (lift hpq)
  obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp (lift hqp)
  exact Subtype.ext (clock_injective C (le_antisymm (clock_path_mono hv) (clock_path_mono hw)))

/-- This square predicate concerns the observer, not a global independence relation. -/
def SafeSquare (C : Context h) (s sa sb t : State C) (a b : Increment C) : Prop :=
  a.coordinate ≠ b.coordinate ∧
    (system C).step s a sa ∧ (system C).step s b sb ∧
    (system C).step sa b t ∧ (system C).step sb a t ∧
    delta C s a sa ∪ delta C sa b t = delta C s b sb ∪ delta C sb a t

theorem safe_square_paths {C : Context h} {s sa sb t : State C} {a b : Increment C}
    (hs : SafeSquare C s sa sb t a b) (L : Ledger C) :
    (observed C).Path [a, b] (s, L) (t, update C (update C L s a sa) sa b t) ∧
    (observed C).Path [b, a] (s, L) (t, update C (update C L s a sa) sa b t) := by
  apply LTS.withMonitor_square hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 L
  simpa only [update, Finset.union_assoc] using congrArg (L ∪ ·) hs.2.2.2.2.2

end MinervaOrder.OccurrenceHistory

/-- info: 'MinervaOrder.OccurrenceHistory.step_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.step_project

/-- info: 'MinervaOrder.OccurrenceHistory.step_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.step_lift

/-- info: 'MinervaOrder.OccurrenceHistory.step_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.step_mono

/-- info: 'MinervaOrder.OccurrenceHistory.step_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.step_level

/-- info: 'MinervaOrder.OccurrenceHistory.step_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.step_ne

/-- info: 'MinervaOrder.OccurrenceHistory.path_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_project

/-- info: 'MinervaOrder.OccurrenceHistory.path_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_lift

/-- info: 'MinervaOrder.OccurrenceHistory.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.terminal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.path_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_mono

/-- info: 'MinervaOrder.OccurrenceHistory.consumption_not_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.consumption_not_loss

/-- info: 'MinervaOrder.OccurrenceHistory.replay_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.replay_iff

/-- info: 'MinervaOrder.OccurrenceHistory.observed_path_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.observed_path_deterministic

/-- info: 'MinervaOrder.OccurrenceHistory.History.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.projection

/-- info: 'MinervaOrder.OccurrenceHistory.History.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.terminal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.History.continuation_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.continuation_lift

/-- info: 'MinervaOrder.OccurrenceHistory.History.physical_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.physical_continuation

/-- info: 'MinervaOrder.OccurrenceHistory.History.outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.outcomes_eq

/-- info: 'MinervaOrder.OccurrenceHistory.History.modal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.modal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.History.physical_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.physical_projection

/-- info: 'MinervaOrder.OccurrenceHistory.History.physical_modal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.physical_modal_iff

/-- info: 'MinervaOrder.OccurrenceHistory.History.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.ext

/-- info: 'MinervaOrder.OccurrenceHistory.committed_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.committed_mono

/-- info: 'MinervaOrder.OccurrenceHistory.commitment_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.commitment_fresh

/-- info: 'MinervaOrder.OccurrenceHistory.path_commitments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_commitments

/-- info: 'MinervaOrder.OccurrenceHistory.path_unique_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_unique_occurrences

/-- info: 'MinervaOrder.OccurrenceHistory.path_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.path_length_bound

/-- info: 'MinervaOrder.OccurrenceHistory.committed_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.committed_subset_iff

/-- info: 'MinervaOrder.OccurrenceHistory.clock_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.clock_strict

/-- info: 'MinervaOrder.OccurrenceHistory.clock_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.clock_injective

/-- info: 'MinervaOrder.OccurrenceHistory.clock_path_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.clock_path_mono

/-- info: 'MinervaOrder.OccurrenceHistory.history_reach_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.history_reach_antisymm

/-- info: 'MinervaOrder.OccurrenceHistory.safe_square_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.safe_square_paths

/-- info: 'MinervaOrder.OccurrenceHistory.History.observed_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.observed_projection

/-- info: 'MinervaOrder.OccurrenceHistory.History.start_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.History.start_reach

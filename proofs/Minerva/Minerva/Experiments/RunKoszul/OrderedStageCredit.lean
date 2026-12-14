import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation

/-!
# Ordered-stage resource credit

The base has two independent reserve/exact-return jobs per stage. All base
events in earlier stages precede those in later stages. A signed helper chain
can interleave with the base. Both endpoints are serial within each stage
and have the helper appended. Admission checks every cut against an upper
cap in two coordinates.
-/

namespace Minerva.Experiments.RunKoszul.OrderedStageCredit

abbrev Charge := Int × Int

/-- Coordinatewise maximum. -/
def maxCharge (a b : Charge) : Charge := (max a.1 b.1, max a.2 b.2)

@[simp] private theorem maxCharge_le {a b c : Charge} :
    maxCharge a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [maxCharge, Prod.le_def, max_le_iff]
  tauto

/-- A stage's two footprints. A false job label denotes the first footprint. -/
structure Stage where
  a : Charge
  b : Charge
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b

def Stage.amount (s : Stage) : Bool → Charge
  | false => s.a
  | true => s.b

theorem Stage.amount_nonneg (s : Stage) (j : Bool) : 0 ≤ s.amount j := by
  cases j
  · exact s.a_nonneg
  · exact s.b_nonneg

/-- Stage ordinal, job label, and phase distinguish base names, even for zero
footprints. Helper ordinals distinguish helper names. Each event carries the
immutable footprint or helper charge specified by its instance. -/
inductive Event where
  | base (stage : Nat) (job returning : Bool) (footprint : Charge)
  | helper (ordinal : Nat) (charge : Charge)
  deriving DecidableEq

def Event.charge : Event → Charge
  | .base _ _ false p => p
  | .base _ _ true p => -p
  | .helper _ q => q

def Event.isBase : Event → Bool
  | .base .. => true
  | .helper .. => false

def Stage.reserve (s : Stage) (t : Nat) (j : Bool) : Event :=
  .base t j false (s.amount j)

def Stage.release (s : Stage) (t : Nat) (j : Bool) : Event :=
  .base t j true (s.amount j)

private def basePart (w : List Event) : List Event := w.filter Event.isBase
private def helperPart (w : List Event) : List Event := w.filter fun e => !e.isBase

@[simp] private theorem basePart_append (p q : List Event) :
    basePart (p ++ q) = basePart p ++ basePart q := List.filter_append p q

@[simp] private theorem helperPart_append (p q : List Event) :
    helperPart (p ++ q) = helperPart p ++ helperPart q := List.filter_append p q

/-- The load is the sum of immutable signed charges up to a cut. -/
def load (w : List Event) : Charge := (w.map Event.charge).sum

@[simp] private theorem load_nil : load [] = 0 := rfl
@[simp] private theorem load_cons (e : Event) (w : List Event) :
    load (e :: w) = e.charge + load w := rfl
@[simp] private theorem load_append (p q : List Event) : load (p ++ q) = load p + load q := by
  simp [load, List.sum_append]

private theorem load_parts (w : List Event) : load w = load (basePart w) + load (helperPart w) := by
  induction w with
  | nil => simp [basePart, helperPart]
  | cons e w ih =>
    cases e <;> simp [basePart, helperPart, Event.isBase] at ih ⊢
    · rw [ih, add_assoc]
    · rw [ih]
      ac_rfl

/-- Every prefix of a word, including the empty prefix, is within the cap. -/
def Admitted (cap : Charge) (w : List Event) : Prop :=
  ∀ p, p <+: w → load p ≤ cap

private def BoundedFrom (offset cap : Charge) (w : List Event) : Prop :=
  ∀ p, p <+: w → offset + load p ≤ cap

private theorem bounded_zero {cap : Charge} {w : List Event} :
    BoundedFrom 0 cap w ↔ Admitted cap w := by simp [BoundedFrom, Admitted]

private theorem bounded_append {offset cap : Charge} {w₁ w₂ : List Event} :
    BoundedFrom offset cap (w₁ ++ w₂) ↔
      BoundedFrom offset cap w₁ ∧ BoundedFrom (offset + load w₁) cap w₂ := by
  constructor
  · intro h
    constructor
    · exact fun p hp => h p (List.prefix_append_of_prefix hp)
    · intro p hp
      simpa only [load_append, add_assoc] using h (w₁ ++ p) (List.prefix_self_append_iff.mpr hp)
  · rintro ⟨left, right⟩ p hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append w₁ w₂) with h | ⟨q, rfl⟩
    · exact left p h
    · simpa only [load_append, add_assoc] using right q (List.prefix_self_append_iff.mp hp)

/-- With the first reserve fixed, these are the three ways to schedule the
stage, so the two choices of first job give exactly the six linear extensions. -/
inductive LocalOrder where
  | serial
  | firstReturns
  | otherReturns
  deriving DecidableEq

def LocalOrder.word (t : Nat) (s : Stage) (first : Bool) : LocalOrder → List Event
  | .serial => [s.reserve t first, s.release t first, s.reserve t (!first), s.release t (!first)]
  | .firstReturns =>
      [s.reserve t first, s.reserve t (!first), s.release t first, s.release t (!first)]
  | .otherReturns =>
      [s.reserve t first, s.reserve t (!first), s.release t (!first), s.release t first]

@[simp] private theorem local_total (t : Nat) (s : Stage) (first : Bool) (o : LocalOrder) :
    load (o.word t s first) = 0 := by
  cases o <;> simp [LocalOrder.word, Stage.reserve, Stage.release, Event.charge,
    add_left_comm, add_comm]

@[simp] private theorem local_base (t : Nat) (s : Stage) (first : Bool) (o : LocalOrder) :
    basePart (o.word t s first) = o.word t s first := by
  cases o <;> rfl

@[simp] private theorem local_helper (t : Nat) (s : Stage) (first : Bool) (o : LocalOrder) :
    helperPart (o.word t s first) = [] := by
  cases o <;> rfl

private theorem local_nodup (t : Nat) (s : Stage) (first : Bool) (o : LocalOrder) :
    (o.word t s first).Nodup := by
  cases o <;> cases first <;> simp [LocalOrder.word, Stage.reserve, Stage.release]

private theorem local_mem_stage {t : Nat} {s : Stage} {first : Bool} {o : LocalOrder}
    {event : Event} (h : event ∈ o.word t s first) :
    ∃ job returning, event = .base t job returning (s.amount job) := by
  cases o <;> simp [LocalOrder.word, Stage.reserve, Stage.release] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

private theorem reserve_mem (t : Nat) (s : Stage) (first job : Bool) (o : LocalOrder) :
    s.reserve t job ∈ o.word t s first := by
  cases o <;> cases first <;> cases job <;>
    simp [LocalOrder.word]

private theorem release_mem (t : Nat) (s : Stage) (first job : Bool) (o : LocalOrder) :
    s.release t job ∈ o.word t s first := by
  cases o <;> cases first <;> cases job <;>
    simp [LocalOrder.word]

private theorem charge_bound_of_split {Q : Charge} {t : Nat} {s : Stage}
    {first : Bool} {o : LocalOrder} (h : s.amount first ≤ Q)
    (h' : s.amount (!first) ≤ Q) (hh : s.amount first + s.amount (!first) ≤ Q)
    (hz : 0 ≤ Q) (p : List Event) (hp : p <+: o.word t s first) : load p ≤ Q := by
  rw [List.prefix_iff_eq_take] at hp
  have htake : ∀ n, load ((o.word t s first).take n) ≤ Q := by
    intro n
    rcases n with _ | _ | _ | _ | n
    all_goals cases o <;>
      simp [LocalOrder.word, Stage.reserve, Stage.release, Event.charge,
        add_comm, add_left_comm, h, h', hh, hz]
  rw [hp]
  exact htake _

private theorem serial_local_bound {Q : Charge} {t : Nat} {s : Stage}
    {first : Bool} (h : s.amount first ≤ Q) (h' : s.amount (!first) ≤ Q)
    (p : List Event) (hp : p <+: LocalOrder.serial.word t s first) : load p ≤ Q := by
  have hz := le_trans (s.amount_nonneg first) h
  rw [List.prefix_iff_eq_take] at hp
  have htake : ∀ n, load ((LocalOrder.serial.word t s first).take n) ≤ Q := by
    intro n
    rcases n with _ | _ | _ | _ | n <;>
      simp [LocalOrder.word, Stage.reserve, Stage.release, Event.charge, add_assoc, h, h', hz]
  rw [hp]
  exact htake _

private theorem local_overlap_bound (t : Nat) (s : Stage) (first : Bool) (o : LocalOrder)
    (p : List Event) (hp : p <+: o.word t s first) : load p ≤ s.a + s.b := by
  have ha : s.a ≤ s.a + s.b := le_add_of_nonneg_right s.b_nonneg
  have hb : s.b ≤ s.a + s.b := le_add_of_nonneg_left s.a_nonneg
  have hz : 0 ≤ s.a + s.b := add_nonneg s.a_nonneg s.b_nonneg
  apply charge_bound_of_split _ _ _ hz p hp <;>
    cases first <;> simp [Stage.amount, ha, hb, add_comm]

structure ScheduledStage where
  stage : Stage
  first : Bool
  order : LocalOrder

/-- Concatenate stage words, with their immutable stage ordinals. -/
def baseWord : Nat → List ScheduledStage → List Event
  | _, [] => []
  | t, s :: tail => s.order.word t s.stage s.first ++ baseWord (t + 1) tail

private theorem base_append (t : Nat) (p q : List ScheduledStage) :
    baseWord t (p ++ q) = baseWord t p ++ baseWord (t + p.length) q := by
  induction p generalizing t with
  | nil => simp [baseWord]
  | cons s p ih => simp [baseWord, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] private theorem base_total (t : Nat) (plan : List ScheduledStage) :
    load (baseWord t plan) = 0 := by
  induction plan generalizing t with
  | nil => rfl
  | cons s plan ih => simp [baseWord, ih]

@[simp] private theorem base_base (t : Nat) (plan : List ScheduledStage) :
    basePart (baseWord t plan) = baseWord t plan := by
  induction plan generalizing t with
  | nil => rfl
  | cons s plan ih => simp [baseWord, ih]

@[simp] private theorem base_helper (t : Nat) (plan : List ScheduledStage) :
    helperPart (baseWord t plan) = [] := by
  induction plan generalizing t with
  | nil => rfl
  | cons s plan ih => simp [baseWord, ih]

private theorem base_mem_stage {t : Nat} {plan : List ScheduledStage}
    {event : Event} (h : event ∈ baseWord t plan) :
    ∃ i job returning q, t ≤ i ∧ event = .base i job returning q := by
  induction plan generalizing t with
  | nil => simp [baseWord] at h
  | cons s plan ih =>
    rw [baseWord, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨j, r, rfl⟩ := local_mem_stage h
      exact ⟨t, j, r, _, le_rfl, rfl⟩
    · obtain ⟨i, j, r, q, hi, rfl⟩ := ih h
      exact ⟨i, j, r, q, by omega, rfl⟩

private theorem base_nodup (t : Nat) (plan : List ScheduledStage) :
    (baseWord t plan).Nodup := by
  induction plan generalizing t with
  | nil => exact .nil
  | cons s plan ih =>
    apply List.nodup_append.mpr ⟨local_nodup .., ih _, ?_⟩
    intro a ha b hb eq
    obtain ⟨j, r, rfl⟩ := local_mem_stage ha
    obtain ⟨i, k, r', q, hi, rfl⟩ := base_mem_stage hb
    injection eq with eq
    omega

/-- The maximum of all job footprints in a stage list, with zero for the empty list. -/
def stagePeak : List Stage → Charge
  | [] => 0
  | s :: ss => maxCharge (maxCharge s.a s.b) (stagePeak ss)

theorem stagePeak_le_iff {ss : List Stage} {cap : Charge} :
    stagePeak ss ≤ cap ↔ 0 ≤ cap ∧ ∀ s ∈ ss, ∀ j, s.amount j ≤ cap := by
  induction ss with
  | nil => simp [stagePeak]
  | cons s ss ih =>
    simp only [stagePeak, maxCharge_le, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨ha, hb⟩, hz, hs⟩
      exact ⟨hz, fun j => by cases j <;> assumption, hs⟩
    · rintro ⟨hz, h, hs⟩
      exact ⟨⟨h false, h true⟩, hz, hs⟩

theorem stagePeak_nonneg (ss : List Stage) : 0 ≤ stagePeak ss := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    exact le_trans ih (⟨le_max_right _ _, le_max_right _ _⟩ : stagePeak ss ≤ stagePeak (s :: ss))

private theorem amount_le_stagePeak {ss : List Stage} {s : Stage} (hs : s ∈ ss) (j : Bool) :
    s.amount j ≤ stagePeak ss :=
  (stagePeak_le_iff.mp le_rfl).2 s hs j

/-- Give an arbitrary signed helper chain its distinct immutable names. -/
def namedHelper : Nat → List Charge → List Event
  | _, [] => []
  | k, q :: qs => .helper k q :: namedHelper (k + 1) qs

@[simp] private theorem helper_length (k : Nat) (qs : List Charge) :
    (namedHelper k qs).length = qs.length := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [namedHelper, ih]

@[simp] private theorem helper_base (k : Nat) (qs : List Charge) :
    basePart (namedHelper k qs) = [] := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simpa [namedHelper, basePart, Event.isBase] using ih (k + 1)

@[simp] private theorem helper_helper (k : Nat) (qs : List Charge) :
    helperPart (namedHelper k qs) = namedHelper k qs := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [namedHelper, helperPart, Event.isBase] at ih ⊢; exact ih (k + 1)

@[simp] private theorem helper_charges (k : Nat) (qs : List Charge) :
    (namedHelper k qs).map Event.charge = qs := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [namedHelper, Event.charge, ih]

private theorem helper_mem_ordinal {k : Nat} {qs : List Charge}
    {event : Event} (h : event ∈ namedHelper k qs) :
    ∃ i q, k ≤ i ∧ event = .helper i q := by
  induction qs generalizing k with
  | nil => simp [namedHelper] at h
  | cons q qs ih =>
    rw [namedHelper, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, q, le_rfl, rfl⟩
    · obtain ⟨i, q, hi, rfl⟩ := ih h
      exact ⟨i, q, by omega, rfl⟩

private theorem helper_nodup (k : Nat) (qs : List Charge) : (namedHelper k qs).Nodup := by
  induction qs generalizing k with
  | nil => exact .nil
  | cons q qs ih =>
    apply List.nodup_cons.mpr ⟨?_, ih _⟩
    intro h
    obtain ⟨i, q', hi, eq⟩ := helper_mem_ordinal h
    injection eq with eq
    omega

private theorem parts_perm (w : List Event) : w.Perm (basePart w ++ helperPart w) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    cases e with
    | base t j r q =>
      simpa [basePart, helperPart, Event.isBase] using ih.cons (Event.base t j r q)
    | helper i q =>
      have h := (ih.cons (Event.helper i q)).trans
        (List.perm_middle.symm : (Event.helper i q :: (basePart w ++ helperPart w)).Perm
          (basePart w ++ Event.helper i q :: helperPart w))
      simpa [basePart, helperPart, Event.isBase] using h

/-- A complete word spells a base linear extension and the entire helper chain,
and is admitted. The two projections fix every occurrence and its charge. -/
def Legal (stages : List Stage) (helper : List Charge) (cap : Charge) (w : List Event) : Prop :=
  (∃ plan : List ScheduledStage,
    plan.map ScheduledStage.stage = stages ∧ basePart w = baseWord 0 plan) ∧
  helperPart w = namedHelper 0 helper ∧ Admitted cap w

theorem Legal.nodup {stages : List Stage} {helper : List Charge} {cap : Charge} {w : List Event}
    (h : Legal stages helper cap w) : w.Nodup := by
  obtain ⟨⟨plan, _, hb⟩, hh, _⟩ := h
  apply (parts_perm w).nodup_iff.mpr
  rw [hb, hh, List.nodup_append]
  refine ⟨base_nodup .., helper_nodup .., ?_⟩
  intro x hx y hy eq
  obtain ⟨i, j, r, q, _, rfl⟩ := base_mem_stage hx
  obtain ⟨k, z, _, rfl⟩ := helper_mem_ordinal hy
  cases eq

/-- An edge exchanges exactly two adjacent immutable names and checks both words. -/
inductive Exchange (stages : List Stage) (helper : List Charge) (cap : Charge) :
    List Event → List Event → Prop
  | adjacent (before : List Event) (x y : Event) (after : List Event)
      (left : Legal stages helper cap (before ++ x :: y :: after))
      (right : Legal stages helper cap (before ++ y :: x :: after)) :
      Exchange stages helper cap (before ++ x :: y :: after) (before ++ y :: x :: after)

private theorem Exchange.symm {ss : List Stage} {helper : List Charge} {cap : Charge}
    {w v : List Event} (h : Exchange ss helper cap w v) : Exchange ss helper cap v w := by
  cases h with
  | adjacent p x y q left right => exact .adjacent p y x q right left

/-- A finite route in the legal named adjacent-exchange graph, with both endpoints admitted. -/
def Connected (stages : List Stage) (helper : List Charge) (cap : Charge)
    (w v : List Event) : Prop :=
  Legal stages helper cap w ∧ Legal stages helper cap v ∧
    Relation.ReflTransGen (Exchange stages helper cap) w v

/-! ## Prefix maxima and serial endpoint admission -/

/-- Maximum prefix load, including the empty prefix. -/
def prefixPeak : List Charge → Charge
  | [] => 0
  | q :: qs => maxCharge 0 (q + prefixPeak qs)

theorem prefixPeak_le_iff {qs : List Charge} {cap : Charge} :
    prefixPeak qs ≤ cap ↔ ∀ p, p <+: qs → p.sum ≤ cap := by
  induction qs generalizing cap with
  | nil => simp [prefixPeak, List.prefix_nil]
  | cons q qs ih =>
    change maxCharge 0 (q + prefixPeak qs) ≤ cap ↔ _
    rw [maxCharge_le, add_comm q, ← le_sub_iff_add_le, ih]
    constructor
    · rintro ⟨zero, tail⟩ p h
      cases p with
      | nil => exact zero
      | cons x p =>
        obtain ⟨r, hr⟩ := h
        simp only [List.cons_append, List.cons.injEq] at hr
        obtain ⟨hx, hr⟩ := hr
        subst x
        simpa [add_comm] using le_sub_iff_add_le.mp (tail p ⟨r, hr⟩)
    · intro h
      refine ⟨h [] List.nil_prefix, ?_⟩
      intro p hp
      exact le_sub_iff_add_le.mpr (by
        simpa [add_comm] using h (q :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

private theorem word_peak_le {w : List Event} {cap : Charge} :
    prefixPeak (w.map Event.charge) ≤ cap ↔ Admitted cap w := by
  rw [prefixPeak_le_iff]
  constructor
  · exact fun h p hp => h (p.map Event.charge) (hp.map _)
  · intro h p hp
    obtain ⟨q, hq⟩ := hp
    obtain ⟨a, b, he, ha, _⟩ := List.map_eq_append_iff.mp hq.symm
    exact ha ▸ h a ⟨b, he.symm⟩

private theorem shifted_peak_le {w : List Event} {a cap : Charge} :
    prefixPeak (w.map Event.charge) + a ≤ cap ↔ ∀ p, p <+: w → load p + a ≤ cap := by
  simp only [← le_sub_iff_add_le, word_peak_le, Admitted]

/-- A single helper index supplies both the activation and the overlap credit.
The activation test includes the empty prefix and every earlier helper prefix. -/
def StageWitness
    (cap : Charge) (helper : List Charge) (s : Stage) (tail : List Stage) : Prop :=
  ∃ j, j ≤ helper.length ∧
    prefixPeak (helper.take j) + stagePeak (s :: tail) ≤ cap ∧
    (helper.take j).sum + (s.a + s.b) ≤ cap

private theorem helper_take (k n : Nat) (qs : List Charge) :
    (namedHelper k qs).take n = namedHelper k (qs.take n) := by
  induction qs generalizing k n with
  | nil => simp [namedHelper]
  | cons q qs ih => cases n <;> simp [namedHelper, ih]

private theorem stageWitness_iff_named {cap : Charge} {helper : List Charge}
    {s : Stage} {tail : List Stage} :
    StageWitness cap helper s tail ↔
      ∃ parked : List Event, parked <+: namedHelper 0 helper ∧
        (∀ p, p <+: parked → load p + stagePeak (s :: tail) ≤ cap) ∧
        load parked + (s.a + s.b) ≤ cap := by
  constructor
  · rintro ⟨j, _, hpeak, hload⟩
    refine ⟨(namedHelper 0 helper).take j, List.take_prefix .., ?_, ?_⟩
    · apply shifted_peak_le.mp
      simpa only [helper_take, helper_charges] using hpeak
    · simpa only [load, helper_take, helper_charges] using hload
  · rintro ⟨parked, hp, hpeak, hload⟩
    refine ⟨parked.length, by simpa using hp.length_le, ?_⟩
    have hpeak' := shifted_peak_le.mpr hpeak
    rw [List.prefix_iff_eq_take] at hp
    rw [hp, helper_take, helper_charges] at hpeak'
    refine ⟨hpeak', ?_⟩
    rw [hp] at hload
    simpa only [load, helper_take, helper_charges] using hload

private def serialAt (s : Stage) (first : Bool) : ScheduledStage := ⟨s, first, .serial⟩

private def SerialPlan (plan : List ScheduledStage) : Prop :=
  ∀ e ∈ plan, e.order = .serial

private theorem serial_base_bound {plan : List ScheduledStage} {t : Nat} {Q : Charge}
    (h : SerialPlan plan) (hz : 0 ≤ Q) (jobs : ∀ s ∈ plan.map ScheduledStage.stage, ∀ j, s.amount j ≤ Q)
    (p : List Event) (hp : p <+: baseWord t plan) : load p ≤ Q := by
  induction plan generalizing t p with
  | nil =>
    have : p = [] := List.prefix_nil.mp hp
    simpa [this] using hz
  | cons s plan ih =>
    have hs : s.order = .serial := h s (.head _)
    rw [baseWord, hs] at hp
    let localWord := LocalOrder.serial.word t s.stage s.first
    rcases List.prefix_or_prefix_of_prefix hp
      (List.prefix_append localWord (baseWord (t + 1) plan)) with pre | ⟨q, rfl⟩
    · exact serial_local_bound (jobs s.stage (by simp) s.first)
        (jobs s.stage (by simp) (!s.first)) p pre
    · rw [load_append, local_total, zero_add]
      exact ih (fun e he => h e (.tail _ he)) (fun e he => jobs e (List.mem_cons_of_mem _ he))
        q (List.prefix_self_append_iff.mp hp)

private theorem serial_base_admit {plan : List ScheduledStage} {t : Nat} {cap : Charge}
    (h : SerialPlan plan) (hcap : stagePeak (plan.map ScheduledStage.stage) ≤ cap) :
    Admitted cap (baseWord t plan) := by
  obtain ⟨hz, jobs⟩ := stagePeak_le_iff.mp hcap
  exact serial_base_bound h hz jobs

private theorem serial_base_peak_bound {plan : List ScheduledStage} {t : Nat}
    (h : SerialPlan plan) {p : List Event} (hp : p <+: baseWord t plan) :
    load p ≤ stagePeak (plan.map ScheduledStage.stage) :=
  serial_base_admit h le_rfl p hp

private theorem serial_base_peak_le {plan : List ScheduledStage} {t : Nat} {cap : Charge}
    (serial : SerialPlan plan) (admit : Admitted cap (baseWord t plan)) :
    stagePeak (plan.map ScheduledStage.stage) ≤ cap := by
  induction plan generalizing t with
  | nil => exact admit [] List.nil_prefix
  | cons s plan ih =>
    have hs : s.order = .serial := serial s (.head _)
    rw [baseWord, hs, ← bounded_zero, bounded_append, local_total, add_zero, bounded_zero,
      bounded_zero] at admit
    have first : s.stage.amount s.first ≤ cap := by
      simpa [Stage.reserve, Event.charge] using admit.1 [s.stage.reserve t s.first]
        (by simp [LocalOrder.word, List.cons_prefix_cons])
    have other : s.stage.amount (!s.first) ≤ cap := by
      simpa [Stage.reserve, Stage.release, Event.charge, ← add_assoc] using
        admit.1 [s.stage.reserve t s.first, s.stage.release t s.first, s.stage.reserve t (!s.first)]
          (by simp [LocalOrder.word, List.cons_prefix_cons])
    refine maxCharge_le.mpr ⟨maxCharge_le.mpr ?_, ih (fun e he => serial e (.tail _ he)) admit.2⟩
    cases h : s.first <;> simp [h, Stage.amount] at first other <;> exact ⟨by assumption, by assumption⟩

private theorem helper_admit_iff {helper : List Charge} {cap : Charge} :
    Admitted cap (namedHelper 0 helper) ↔ prefixPeak helper ≤ cap := by
  rw [← word_peak_le, helper_charges]

/-- The serial orientation function is read at each stage's zero-based ordinal. -/
def serialPlan (orientation : Nat → Bool) : Nat → List Stage → List ScheduledStage
  | _, [] => []
  | t, s :: tail => serialAt s (orientation t) :: serialPlan orientation (t + 1) tail

private theorem serialPlan_serial (orientation : Nat → Bool) (t : Nat) (ss : List Stage) :
    SerialPlan (serialPlan orientation t ss) := by
  induction ss generalizing t with
  | nil => simp [SerialPlan, serialPlan]
  | cons s ss ih =>
    have htail := ih (t + 1)
    simpa [SerialPlan, serialPlan, serialAt] using htail

@[simp] private theorem serialPlan_stages (orientation : Nat → Bool) (t : Nat) (ss : List Stage) :
    (serialPlan orientation t ss).map ScheduledStage.stage = ss := by
  induction ss generalizing t with
  | nil => rfl
  | cons s ss ih => simp [serialPlan, serialAt, ih]

private theorem serialPlan_append (orientation : Nat → Bool) (t : Nat) (p q : List Stage) :
    serialPlan orientation t (p ++ q) =
      serialPlan orientation t p ++ serialPlan orientation (t + p.length) q := by
  induction p generalizing t with
  | nil => simp [serialPlan]
  | cons s p ih =>
    simp [serialPlan, ih, Nat.add_comm, Nat.add_left_comm]

/-- A serial base with the entire helper appended. -/
def endpoint (stages : List Stage) (helper : List Charge) (orientation : Nat → Bool) :
    List Event :=
  baseWord 0 (serialPlan orientation 0 stages) ++ namedHelper 0 helper

/-- Every serial appended endpoint has the same admission test. -/
theorem endpoint_legal_iff (stages : List Stage) (helper : List Charge)
    (cap : Charge) (orientation : Nat → Bool) :
    Legal stages helper cap (endpoint stages helper orientation) ↔
      stagePeak stages ≤ cap ∧ prefixPeak helper ≤ cap := by
  have ha : Admitted cap (endpoint stages helper orientation) ↔
      Admitted cap (baseWord 0 (serialPlan orientation 0 stages)) ∧
        Admitted cap (namedHelper 0 helper) := by
    rw [endpoint, ← bounded_zero, bounded_append, base_total, add_zero, bounded_zero, bounded_zero]
  constructor
  · intro h
    obtain ⟨hb, hh⟩ := ha.mp h.2.2
    exact ⟨by simpa using serial_base_peak_le (serialPlan_serial orientation 0 stages) hb,
      helper_admit_iff.mp hh⟩
  · rintro ⟨hb, hh⟩
    refine ⟨⟨serialPlan orientation 0 stages, serialPlan_stages .., ?_⟩, ?_, ha.mpr ⟨?_, ?_⟩⟩
    · rw [endpoint, basePart, List.filter_append]
      change basePart _ ++ basePart _ = _
      simp
    · rw [endpoint, helperPart, List.filter_append]
      change helperPart _ ++ helperPart _ = _
      simp
    · exact serial_base_admit (serialPlan_serial orientation 0 stages) (by simpa using hb)
    · exact helper_admit_iff.mpr hh

/-! ## Parking, exchanging a stage, and restoring the helper -/

private theorem parts_of_helper {w : List Event} {k : Nat} {helper : List Charge}
    (h : ∀ e ∈ w, e ∈ namedHelper k helper) : basePart w = [] ∧ helperPart w = w := by
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨i, q, _, rfl⟩ := helper_mem_ordinal (h e he)
    simp [Event.isBase]
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i, q, _, rfl⟩ := helper_mem_ordinal (h e he)
    rfl

private theorem parts_of_base {w : List Event} {t : Nat} {plan : List ScheduledStage}
    (h : ∀ e ∈ w, e ∈ baseWord t plan) : basePart w = w ∧ helperPart w = [] := by
  constructor
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i, j, r, q, _, rfl⟩ := base_mem_stage (h e he)
    rfl
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨i, j, r, q, _, rfl⟩ := base_mem_stage (h e he)
    simp [Event.isBase]

private theorem scoped_base_admit {past : List ScheduledStage} {stages : List Stage} {cap : Charge}
    (h : SerialPlan past) (admit : stagePeak stages ≤ cap)
    (contained : ∀ s ∈ past.map ScheduledStage.stage, s ∈ stages) :
    Admitted cap (baseWord 0 past) := by
  obtain ⟨hz, jobs⟩ := stagePeak_le_iff.mp admit
  exact serial_base_bound h hz (fun s hs => jobs s (contained s hs))

private abbrev Route (stages : List Stage) (helper : List Charge) (cap : Charge) :=
  Relation.ReflTransGen (Exchange stages helper cap)

/-- During parking the base within the affected suffix stays serial. The
helper contribution there is a prefix of the selected activation prefix. -/
private theorem parking_legal {stages : List Stage} {helper : List Charge} {cap : Charge}
    {past suffix : List ScheduledStage} (stagesEq : (past ++ suffix).map ScheduledStage.stage = stages)
    (pastSafe : Admitted cap (baseWord 0 past)) (serial : SerialPlan suffix)
    {mid hp trail selected : List Event}
    (baseEq : basePart mid = baseWord past.length suffix) (helpEq : helperPart mid = hp)
    (split : hp ++ trail = namedHelper 0 helper) (hpre : hp <+: selected)
    (activation : ∀ p, p <+: selected →
      load p + stagePeak (suffix.map ScheduledStage.stage) ≤ cap)
    (helperSafe : Admitted cap (namedHelper 0 helper)) :
    Legal stages helper cap (baseWord 0 past ++ (mid ++ trail)) := by
  have ht := parts_of_helper (w := trail)
    (fun e h => split ▸ List.mem_append_right hp h)
  have total : load mid = load hp := by
    rw [load_parts, baseEq, helpEq, base_total, zero_add]
  refine ⟨⟨past ++ suffix, stagesEq, ?_⟩, ?_, ?_⟩
  · simp [baseEq, ht.1, base_append]
  · simpa [helpEq, ht.2] using split
  · apply bounded_zero.mp
    rw [bounded_append, base_total, add_zero, bounded_zero, bounded_append, zero_add, total]
    refine ⟨pastSafe, ?_, ?_⟩
    · intro p hp'
      have hb : basePart p <+: baseWord past.length suffix :=
        baseEq ▸ List.IsPrefix.filter Event.isBase hp'
      have hhp : helperPart p <+: helperPart mid :=
        List.IsPrefix.filter (fun e : Event => !e.isBase) hp'
      rw [helpEq] at hhp
      have hh := hhp.trans hpre
      rw [zero_add, load_parts, add_comm]
      exact le_trans (add_le_add_right (serial_base_peak_bound serial hb) _) (activation _ hh)
    · rw [← split, ← bounded_zero, bounded_append, zero_add] at helperSafe
      exact helperSafe.2

private theorem swap_across {stages : List Stage} {helper : List Charge} {cap : Charge}
    (fixed through trail : List Event) (e : Event)
    (legal : ∀ left right, left ++ right = through →
      Legal stages helper cap (fixed ++ (left ++ e :: (right ++ trail)))) :
    Route stages helper cap (fixed ++ (through ++ e :: trail)) (fixed ++ (e :: (through ++ trail))) := by
  induction through generalizing fixed with
  | nil => exact .refl
  | cons x xs ih =>
    have go := ih (fixed ++ [x]) (fun left right h => by
      simpa [List.append_assoc] using legal (x :: left) right (by simp [h]))
    simp only [List.append_assoc, List.singleton_append] at go
    have swap := Exchange.adjacent fixed x e (xs ++ trail)
      (by simpa using legal [x] xs rfl) (by simpa using legal [] (x :: xs) rfl)
    simpa [List.append_assoc] using go.tail swap

/-- Move the selected helper names left through the serial suffix, one
adjacent exchange at a time and in their original helper order. -/
private theorem move_to_parked {stages : List Stage} {helper : List Charge} {cap : Charge}
    {past suffix : List ScheduledStage}
    (stagesEq : (past ++ suffix).map ScheduledStage.stage = stages)
    (pastSafe : Admitted cap (baseWord 0 past)) (serial : SerialPlan suffix)
    {selected : List Event}
    (activation : ∀ p, p <+: selected →
      load p + stagePeak (suffix.map ScheduledStage.stage) ≤ cap)
    (helperSafe : Admitted cap (namedHelper 0 helper))
    (moved todo trail : List Event)
    (selectedSplit : moved ++ todo = selected) (split : selected ++ trail = namedHelper 0 helper) :
    Route stages helper cap
      (baseWord 0 past ++ (moved ++ (baseWord past.length suffix ++ (todo ++ trail))))
      (baseWord 0 past ++ (selected ++ (baseWord past.length suffix ++ trail))) := by
  induction todo generalizing moved with
  | nil =>
    simp only [List.append_nil] at selectedSplit
    subst moved
    exact .refl
  | cons e rest ih =>
    have activationPrefix : moved ++ [e] <+: selected :=
      ⟨rest, by simpa [List.append_assoc] using selectedSplit⟩
    have helperPrefix : moved ++ [e] <+: namedHelper 0 helper :=
      activationPrefix.trans ⟨trail, split⟩
    have hm := parts_of_helper (w := moved) (fun x hx =>
      List.IsPrefix.mem (List.mem_append_left [e] hx) helperPrefix)
    have he := parts_of_helper (w := [e]) (fun x hx =>
      List.IsPrefix.mem (List.mem_append_right moved hx) helperPrefix)
    have same := swap_across (baseWord 0 past ++ moved) (baseWord past.length suffix) (rest ++ trail) e
      (stages := stages) (helper := helper) (cap := cap)
    have step := same (fun left right eq => by
      have hl := parts_of_base (w := left) (fun x hx => eq ▸ List.mem_append_left right hx)
      have hr := parts_of_base (w := right) (fun x hx => eq ▸ List.mem_append_right left hx)
      have hb : basePart (moved ++ (left ++ e :: right)) = baseWord past.length suffix := by
        have he' : basePart (e :: right) = basePart right := by
          simpa only [List.singleton_append, he.1, List.nil_append] using basePart_append [e] right
        simp [hm.1, hl.1, he', hr.1, eq]
      have hh : helperPart (moved ++ (left ++ e :: right)) = moved ++ [e] := by
        have he' : helperPart (e :: right) = [e] := by
          simpa only [List.singleton_append, he.2, hr.2, List.append_nil] using helperPart_append [e] right
        simp [hm.2, hl.2, he']
      have hs : (moved ++ [e]) ++ (rest ++ trail) = namedHelper 0 helper := by
        simpa [List.append_assoc] using (congrArg (fun w => w ++ trail) selectedSplit).trans split
      simpa [List.append_assoc] using parking_legal stagesEq pastSafe serial hb hh hs
        activationPrefix activation helperSafe)
    have finish := ih (moved ++ [e]) (by simpa [List.append_assoc] using selectedSplit)
    have step' :
      Route stages helper cap
        (baseWord 0 past ++ (moved ++ (baseWord past.length suffix ++ ((e :: rest) ++ trail))))
        (baseWord 0 past ++ ((moved ++ [e]) ++
        (baseWord past.length suffix ++ (rest ++ trail)))) := by
      simpa [List.append_assoc] using step
    exact step'.trans finish

private theorem local_swaps {stages : List Stage} {helper : List Charge} {cap : Charge}
    (before after : List Event) (t : Nat) (s : Stage) (f : Bool)
    (good : ∀ (j : Bool) (o : LocalOrder), Legal stages helper cap (before ++ (o.word t s j ++ after))) :
    Route stages helper cap
      (before ++ (LocalOrder.serial.word t s f ++ after))
      (before ++ (LocalOrder.serial.word t s (!f) ++ after)) := by
  let A := s.reserve t f
  let A' := s.release t f
  let B := s.reserve t (!f)
  let B' := s.release t (!f)
  have step₁ : Exchange stages helper cap
      (before ++ [A, A', B, B'] ++ after) (before ++ [A, B, A', B'] ++ after) := by
    simpa [List.append_assoc] using Exchange.adjacent (before ++ [A]) A' B (B' :: after)
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good f .serial)
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good f .firstReturns)
  have step₂ : Exchange stages helper cap
      (before ++ [A, B, A', B'] ++ after) (before ++ [B, A, A', B'] ++ after) := by
    simpa [List.append_assoc] using Exchange.adjacent before A B (A' :: B' :: after)
      (by simpa [LocalOrder.word, A, A', B, B'] using good f .firstReturns)
      (by simpa [LocalOrder.word, A, A', B, B'] using good (!f) .otherReturns)
  have step₃ : Exchange stages helper cap
      (before ++ [B, A, A', B'] ++ after) (before ++ [B, A, B', A'] ++ after) := by
    simpa [List.append_assoc] using Exchange.adjacent (before ++ [B, A]) A' B' after
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good (!f) .otherReturns)
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good (!f) .firstReturns)
  have step₄ : Exchange stages helper cap
      (before ++ [B, A, B', A'] ++ after) (before ++ [B, B', A, A'] ++ after) := by
    simpa [List.append_assoc] using Exchange.adjacent (before ++ [B]) A B' (A' :: after)
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good (!f) .firstReturns)
      (by simpa [LocalOrder.word, A, A', B, B', List.append_assoc] using good (!f) .serial)
  simpa [LocalOrder.word, A, A', B, B'] using
    (((Relation.ReflTransGen.single step₁).tail step₂).tail step₃).tail step₄

private theorem reverse_route {stages : List Stage} {helper : List Charge} {cap : Charge}
    {w v : List Event} (h : Route stages helper cap w v) : Route stages helper cap v w := by
  induction h with
  | refl => rfl
  | tail _ swap ih => exact (Relation.ReflTransGen.single swap.symm).trans ih

private theorem serial_of_cons {s : Stage} {f : Bool} {tail : List ScheduledStage}
    (h : SerialPlan tail) : SerialPlan (serialAt s f :: tail) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rfl
  · exact h x hx

private theorem parked_order_legal {stages : List Stage} {helper : List Charge} {cap : Charge}
    {past tail : List ScheduledStage} {s : Stage}
    (stageEq : past.map ScheduledStage.stage ++ s :: tail.map ScheduledStage.stage = stages)
    (pastSafe : Admitted cap (baseWord 0 past)) (serial : SerialPlan tail)
    {parked trail : List Event} (split : parked ++ trail = namedHelper 0 helper)
    (activation : load parked + stagePeak (s :: tail.map ScheduledStage.stage) ≤ cap)
    (overlap : load parked + (s.a + s.b) ≤ cap)
    (helperSafe : Admitted cap (namedHelper 0 helper)) (j : Bool) (o : LocalOrder) :
    Legal stages helper cap
      (baseWord 0 past ++ (parked ++ (o.word past.length s j ++
        (baseWord (past.length + 1) tail ++ trail)))) := by
  have hparked := parts_of_helper (w := parked) (fun e h => split ▸ List.mem_append_left trail h)
  have htrail := parts_of_helper (w := trail) (fun e h => split ▸ List.mem_append_right parked h)
  rw [← split, ← bounded_zero, bounded_append, zero_add] at helperSafe
  refine ⟨⟨past ++ ⟨s, j, o⟩ :: tail, by simpa using stageEq, ?_⟩, ?_, ?_⟩
  · simp [hparked.1, htrail.1, base_append, baseWord]
  · simpa [hparked.2, htrail.2] using split
  · apply bounded_zero.mp
    rw [bounded_append, base_total, add_zero, bounded_zero, bounded_append, zero_add,
      bounded_append, local_total, add_zero, bounded_append, base_total, add_zero]
    refine ⟨pastSafe, helperSafe.1, ?_, ?_, helperSafe.2⟩
    · intro p hp
      exact le_trans (add_le_add_right (local_overlap_bound _ _ _ _ p hp) _) overlap
    · intro p hp
      have hmax : load p ≤ stagePeak (s :: tail.map ScheduledStage.stage) :=
        serial_base_bound serial (stagePeak_nonneg _) (fun _ hz k =>
          amount_le_stagePeak (List.mem_cons_of_mem s hz) k) p hp
      exact le_trans (add_le_add_right hmax _) activation

/-- One stage operation parks a real helper prefix, exchanges the two whole
jobs in four adjacent swaps, and restores the same appended helper chain. -/
theorem flip_serial_stage {stages : List Stage} {helper : List Charge} {cap : Charge}
    {past tail : List ScheduledStage} {s : Stage}
    (stageEq : past.map ScheduledStage.stage ++ s :: tail.map ScheduledStage.stage = stages)
    (pastSerial : ∀ x ∈ past, x.order = .serial) (tailSerial : ∀ x ∈ tail, x.order = .serial)
    (baseSafe : stagePeak stages ≤ cap) (helperSafe : prefixPeak helper ≤ cap)
    (witness : StageWitness cap helper s (tail.map ScheduledStage.stage)) (f : Bool) :
    Route stages helper cap
      (baseWord 0 (past ++ serialAt s f :: tail) ++ namedHelper 0 helper)
      (baseWord 0 (past ++ serialAt s (!f) :: tail) ++ namedHelper 0 helper) := by
  obtain ⟨parked, ⟨trail, split⟩, activation, overlap⟩ := stageWitness_iff_named.mp witness
  have hs := helper_admit_iff.mpr helperSafe
  have hp := scoped_base_admit pastSerial baseSafe (fun x hx =>
    stageEq ▸ List.mem_append_left _ hx)
  have park (j : Bool) : Route stages helper cap
      (baseWord 0 (past ++ serialAt s j :: tail) ++ namedHelper 0 helper)
      (baseWord 0 past ++ (parked ++ (LocalOrder.serial.word past.length s j ++
        (baseWord (past.length + 1) tail ++ trail)))) := by
    simpa [base_append, baseWord, serialAt, List.append_assoc, split] using move_to_parked
      (past := past) (suffix := serialAt s j :: tail) (by simpa [serialAt] using stageEq)
      hp (serial_of_cons tailSerial) (by simpa [serialAt] using activation) hs [] parked trail rfl split
  have changeStage := local_swaps (baseWord 0 past ++ parked)
    (baseWord (past.length + 1) tail ++ trail) past.length s f (fun j o => by
      simpa [List.append_assoc] using parked_order_legal stageEq hp tailSerial split
        (activation parked (List.prefix_refl _)) overlap hs j o)
  have flip : Route stages helper cap
      (baseWord 0 past ++ (parked ++ (LocalOrder.serial.word past.length s f ++
        (baseWord (past.length + 1) tail ++ trail))))
      (baseWord 0 past ++ (parked ++ (LocalOrder.serial.word past.length s (!f) ++
        (baseWord (past.length + 1) tail ++ trail)))) := by
    simpa [List.append_assoc] using changeStage
  exact (park f).trans (flip.trans (reverse_route (park (!f))))

/-! ## Joining stage routes -/

/-- Only stages whose endpoint orientations differ need a witness. The
unchanged stages in the suffix still contribute to the activation bound. -/
def StagesCredited (stages : List Stage) (helper : List Charge) (cap : Charge)
    (source target : Nat → Bool) : Prop :=
  ∀ pre s tail, pre ++ s :: tail = stages → source pre.length ≠ target pre.length →
    StageWitness cap helper s tail

@[simp] private theorem serialPlan_length (orientation : Nat → Bool) (t : Nat) (ss : List Stage) :
    (serialPlan orientation t ss).length = ss.length := by
  simpa only [List.length_map] using congrArg List.length (serialPlan_stages orientation t ss)

private theorem join_stage_routes {stages : List Stage} {helper : List Charge} {cap : Charge}
    {source target : Nat → Bool} (baseSafe : stagePeak stages ≤ cap)
    (helperSafe : prefixPeak helper ≤ cap)
    (witnesses : StagesCredited stages helper cap source target)
    (past rest : List Stage) (split : past ++ rest = stages) :
    Route stages helper cap
      (baseWord 0 (serialPlan target 0 past ++ serialPlan source past.length rest) ++ namedHelper 0 helper)
      (endpoint stages helper target) := by
  induction rest generalizing past with
  | nil =>
    have eq : past = stages := by simpa using split
    subst past
    simp only [serialPlan, List.append_nil, endpoint]
    exact .refl
  | cons s rest ih =>
    let pre := serialPlan target 0 past
    let tail := serialPlan source (past.length + 1) rest
    have stageEq : pre.map ScheduledStage.stage ++ s :: tail.map ScheduledStage.stage = stages := by
      simpa [pre, tail] using split
    have move : Route stages helper cap
        (baseWord 0 (pre ++ serialAt s (source past.length) :: tail) ++ namedHelper 0 helper)
        (baseWord 0 (pre ++ serialAt s (target past.length) :: tail) ++ namedHelper 0 helper) := by
      by_cases eq : source past.length = target past.length
      · rw [eq]
      · have rev : (!source past.length) = target past.length := by
          cases a : source past.length <;> cases b : target past.length <;> simp_all
        have witness := witnesses past s rest split eq
        simpa only [rev] using flip_serial_stage stageEq (serialPlan_serial target 0 past)
          (serialPlan_serial source (past.length + 1) rest) baseSafe helperSafe
          (by simpa [tail] using witness) (source past.length)
    have finish := ih (past ++ [s]) (by simpa [List.append_assoc] using split)
    simp only [serialPlan_append, List.length_append, List.length_singleton, Nat.zero_add,
      List.append_assoc, serialPlan] at finish
    exact move.trans finish

/-- Independent witnesses for changed stages yield an actual route of legal
adjacent exchanges. Each stage operation restores the appended helper. -/
theorem connected_of_stageWitnesses {stages : List Stage} {helper : List Charge} {cap : Charge}
    {source target : Nat → Bool} (baseSafe : stagePeak stages ≤ cap)
    (helperSafe : prefixPeak helper ≤ cap)
    (witnesses : StagesCredited stages helper cap source target) :
    Connected stages helper cap (endpoint stages helper source) (endpoint stages helper target) := by
  refine ⟨(endpoint_legal_iff stages helper cap source).mpr ⟨baseSafe, helperSafe⟩,
    (endpoint_legal_iff stages helper cap target).mpr ⟨baseSafe, helperSafe⟩, ?_⟩
  simpa [serialPlan, endpoint] using
    join_stage_routes baseSafe helperSafe witnesses [] stages rfl

/-! ## Forced named exchanges -/

@[simp] private theorem basePart_base_cons (t : Nat) (j r : Bool) (q : Charge) (w : List Event) :
    basePart (.base t j r q :: w) = .base t j r q :: basePart w := rfl

@[simp] private theorem basePart_helper_cons (i : Nat) (q : Charge) (w : List Event) :
    basePart (.helper i q :: w) = basePart w := rfl

@[simp] private theorem helperPart_base_cons (t : Nat) (j r : Bool) (q : Charge) (w : List Event) :
    helperPart (.base t j r q :: w) = helperPart w := rfl

@[simp] private theorem helperPart_helper_cons (i : Nat) (q : Charge) (w : List Event) :
    helperPart (.helper i q :: w) = .helper i q :: helperPart w := rfl

private theorem nodup_split_absent {x : Event} {p q : List Event}
    (h : (p ++ x :: q).Nodup) : x ∉ p ∧ x ∉ q := by
  obtain ⟨_, rest, disjoint⟩ := List.nodup_append.mp h
  exact ⟨fun hx => disjoint x hx x (List.mem_cons_self ..) rfl, (List.nodup_cons.mp rest).1⟩

private theorem unique_split_at {x : Event} {p q p' q' : List Event}
    (h : (p ++ x :: q).Nodup) (eq : p ++ x :: q = p' ++ x :: q') :
    p = p' ∧ q = q' := by
  have hn := (nodup_split_absent h).1
  have hn' := (nodup_split_absent (eq ▸ h)).1
  have len := congrArg (List.idxOf x) eq
  rw [List.idxOf_append_of_notMem hn, List.idxOf_append_of_notMem hn',
    List.idxOf_cons_self, List.idxOf_cons_self, Nat.add_zero, Nat.add_zero] at len
  have a : p <+: p ++ x :: q := List.prefix_append ..
  have b : p' <+: p ++ x :: q := eq.symm ▸ List.prefix_append p' (x :: q')
  have eqPre := (List.prefix_or_prefix_of_prefix a b).elim
    (fun h' => h'.eq_of_length len) (fun h' => (h'.eq_of_length len.symm).symm)
  subst p'
  exact ⟨rfl, List.cons.inj ((List.append_right_inj p).mp eq) |>.2⟩

private def pairView (x y : Event) (w : List Event) : List Event :=
  w.filter fun e => decide (e = x ∨ e = y)

private theorem pairView_comm (x y : Event) (w : List Event) :
    pairView x y w = pairView y x w := by
  simp only [pairView, or_comm]

private theorem pairView_single {x y : Event} {w : List Event} (hn : w.Nodup)
    (hx : x ∈ w) (hy : y ∉ w) : pairView x y w = [x] := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  have hx' := nodup_split_absent hn
  have empty (l : List Event) (noX : x ∉ l) (noY : y ∉ l) : pairView x y l = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp only [decide_eq_true_eq]
    rintro (rfl | rfl)
    · exact noX he
    · exact noY he
  have hp := empty p hx'.1 (fun h => hy (List.mem_append_left (x :: q) h))
  have hq := empty q hx'.2 (fun h => hy (List.mem_append_right p (List.mem_cons_of_mem x h)))
  have hc : pairView x y (x :: q) = x :: pairView x y q := by simp [pairView]
  calc
    pairView x y (p ++ x :: q) = pairView x y p ++ pairView x y (x :: q) :=
      List.filter_append p (x :: q)
    _ = [x] := by rw [hp, hc, hq]; rfl

private theorem pairView_order {x y : Event} {l r : List Event} (hn : (l ++ r).Nodup)
    (hx : x ∈ l) (hy : y ∈ r) : pairView x y (l ++ r) = [x, y] := by
  obtain ⟨hl, hr, disjoint⟩ := List.nodup_append.mp hn
  have hyl : y ∉ l := fun h => disjoint y h y hy rfl
  have hxr : x ∉ r := fun h => disjoint x hx x h rfl
  have left := pairView_single hl hx hyl
  have right := (pairView_comm x y r).trans (pairView_single hr hy hxr)
  change (l ++ r).filter _ = _
  rw [List.filter_append]
  change pairView x y l ++ pairView x y r = _
  rw [left, right]
  rfl

private theorem different_pair_swapped {x y a b : Event} {pre tail : List Event}
    (diff : pairView x y (pre ++ a :: b :: tail) ≠ pairView x y (pre ++ b :: a :: tail)) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_contra h
  apply diff
  by_cases ha : a = x ∨ a = y <;> by_cases hb : b = x ∨ b = y
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  all_goals simp [pairView, ha, hb]

/-- A changed two-name projection along a route forces an exchange of
those very names. Either incident word is reachable from the source. -/
private theorem required_exchange {stages : List Stage} {helper : List Charge} {cap : Charge}
    {x y : Event} {w v : List Event} (route : Route stages helper cap w v)
    (diff : pairView x y w ≠ pairView x y v) :
    ∃ pre tail, Route stages helper cap w (pre ++ x :: y :: tail) ∧
      Legal stages helper cap (pre ++ x :: y :: tail) := by
  induction route with
  | refl => exact (diff rfl).elim
  | @tail mid last before swap ih =>
    by_cases hd : pairView x y w ≠ pairView x y mid
    · exact ih hd
    · have different : pairView x y mid ≠ pairView x y last :=
        fun h => diff ((not_not.mp hd).trans h)
      cases swap with
      | adjacent pre a b tail left right =>
        rcases different_pair_swapped different with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨pre, tail, before, left⟩
        · exact ⟨pre, tail, before.tail (.adjacent pre _ _ tail left right), right⟩

private theorem local_release_split (s : Stage) (t : Nat) (f j : Bool) (o : LocalOrder) :
    ∃ before after, o.word t s f = before ++ s.release t j :: after ∧
      s.amount j ≤ load before := by
  have hf := s.amount_nonneg f
  have hg := s.amount_nonneg (!f)
  by_cases same : j = f
  · subst j
    cases o with
    | serial =>
      exact ⟨[s.reserve t f], [s.reserve t (!f), s.release t (!f)], rfl,
        by simp [Stage.reserve, Event.charge]⟩
    | firstReturns =>
      exact ⟨[s.reserve t f, s.reserve t (!f)], [s.release t (!f)], rfl,
        by simpa [Stage.reserve, Event.charge] using le_add_of_nonneg_right (a := s.amount f) hg⟩
    | otherReturns =>
      exact ⟨[s.reserve t f, s.reserve t (!f), s.release t (!f)], [], rfl,
        by simp [Stage.reserve, Stage.release, Event.charge]⟩
  · have other : j = !f := by cases f <;> cases j <;> simp_all
    subst j
    cases o with
    | serial =>
      exact ⟨[s.reserve t f, s.release t f, s.reserve t (!f)], [], rfl,
        by simp [Stage.reserve, Stage.release, Event.charge, ← add_assoc]⟩
    | firstReturns =>
      exact ⟨[s.reserve t f, s.reserve t (!f), s.release t f], [], rfl,
        by simp [Stage.reserve, Stage.release, Event.charge, add_comm, ← add_assoc]⟩
    | otherReturns =>
      exact ⟨[s.reserve t f, s.reserve t (!f)], [s.release t f], rfl,
        by simpa [Stage.reserve, Event.charge] using le_add_of_nonneg_left (a := s.amount (!f)) hf⟩

private theorem base_release_split {event : Event} {t : Nat} {plan : List ScheduledStage}
    {i : Nat} {j : Bool} {q : Charge} (name : event = .base i j true q)
    (mem : event ∈ baseWord t plan) :
    ∃ p r, baseWord t plan = p ++ event :: r ∧ q ≤ load p := by
  induction plan generalizing t with
  | nil => simp [baseWord] at mem
  | cons stage tail ih =>
    rw [baseWord, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨job, leaving, he⟩ := local_mem_stage h
      obtain ⟨_, _, leavingEq, amountEq⟩ := Event.base.inj (name.symm.trans he)
      subst leaving
      obtain ⟨p, r, shape, bound⟩ := local_release_split stage.stage t stage.first job stage.order
      refine ⟨p, r ++ baseWord (t + 1) tail, ?_, amountEq.symm ▸ bound⟩
      simp [baseWord, shape, he, Stage.release, List.append_assoc]
    · obtain ⟨p, r, shape, bound⟩ := ih h
      refine ⟨stage.order.word t stage.stage stage.first ++ p, r, ?_, ?_⟩
      · simp [baseWord, shape, List.append_assoc]
      · simpa using bound

private theorem load_before_release {t : Nat} {plan : List ScheduledStage}
    {s : Stage} {i : Nat} {j : Bool} {pre tail : List Event}
    (eq : pre ++ s.release i j :: tail = baseWord t plan) :
    s.amount j ≤ load pre := by
  have mem : s.release i j ∈ baseWord t plan := eq ▸ List.mem_append_cons_self
  obtain ⟨l, r, shape, bound⟩ := base_release_split (event := s.release i j) rfl mem
  have h : (pre ++ s.release i j :: tail).Nodup := eq.symm ▸ base_nodup t plan
  rw [(unique_split_at h (eq.trans shape)).1]
  exact bound

private theorem some_release_mem {t : Nat} {plan : List ScheduledStage} {s : Stage}
    (mem : s ∈ plan.map ScheduledStage.stage) (j : Bool) :
    ∃ i, s.release i j ∈ baseWord t plan := by
  induction plan generalizing t with
  | nil => simp at mem
  | cons e plan ih =>
    simp only [List.map_cons, List.mem_cons] at mem
    rcases mem with eq | mem
    · subst s
      exact ⟨t, List.mem_append_left _ (release_mem ..)⟩
    · obtain ⟨i, hi⟩ := ih (t := t + 1) mem
      exact ⟨i, List.mem_append_right _ hi⟩

private theorem scheduled_split {plan : List ScheduledStage} {pre tail : List Stage} {s : Stage}
    (shape : plan.map ScheduledStage.stage = pre ++ s :: tail) :
    ∃ before after f o, plan = before ++ ⟨s, f, o⟩ :: after ∧
      before.map ScheduledStage.stage = pre ∧ after.map ScheduledStage.stage = tail := by
  obtain ⟨before, localAndAfter, rfl, hb, hla⟩ := List.map_eq_append_iff.mp shape
  cases localAndAfter with
  | nil => simp at hla
  | cons e after =>
    obtain ⟨st, f, o⟩ := e
    simp only [List.map_cons, List.cons.injEq] at hla
    obtain ⟨rfl, he⟩ := hla
    exact ⟨before, after, f, o, rfl, hb, he⟩

/-! ## The cut loads at forced crossings -/

private theorem base_mem_of_same_stages {left right : List ScheduledStage} {t : Nat} {e : Event}
    (same : left.map ScheduledStage.stage = right.map ScheduledStage.stage)
    (h : e ∈ baseWord t left) : e ∈ baseWord t right := by
  induction left generalizing right t with
  | nil => simp [baseWord] at h
  | cons l left ih =>
    cases right with
    | nil => simp at same
    | cons r right =>
      obtain ⟨fields, tails⟩ := List.cons.inj same
      rw [baseWord, List.mem_append] at h ⊢
      rcases h with h | h
      · left
        obtain ⟨job, returning, rfl⟩ := local_mem_stage h
        cases returning
        · simpa only [← fields, Stage.reserve] using (reserve_mem t r.stage r.first job r.order)
        · simpa only [← fields, Stage.release] using (release_mem t r.stage r.first job r.order)
      · exact Or.inr (ih tails h)

private theorem endpoint_reserve_view (pre tail : List Stage) (s : Stage) (helper : List Charge)
    (orientation : Nat → Bool) {cap : Charge}
    (legal : Legal (pre ++ s :: tail) helper cap (endpoint (pre ++ s :: tail) helper orientation)) :
    pairView (s.reserve pre.length (orientation pre.length))
        (s.reserve pre.length (!orientation pre.length))
        (endpoint (pre ++ s :: tail) helper orientation) =
      [s.reserve pre.length (orientation pre.length), s.reserve pre.length (!orientation pre.length)] := by
  let t := pre.length
  let f := orientation t
  let left := baseWord 0 (serialPlan orientation 0 pre) ++ [s.reserve t f, s.release t f]
  let right := [s.reserve t (!f), s.release t (!f)] ++
    (baseWord (t + 1) (serialPlan orientation (t + 1) tail) ++ namedHelper 0 helper)
  have eq : endpoint (pre ++ s :: tail) helper orientation = left ++ right := by
    simp [endpoint, serialPlan_append, base_append, baseWord, serialPlan, serialAt, LocalOrder.word,
      left, right, t, f, List.append_assoc]
  rw [eq]
  exact pairView_order (eq ▸ legal.nodup) (by simp [left, f, t]) (by simp [right, f, t])

private theorem base_at_reserve_crossing {p q prior later : List Event} {s : Stage} {t : Nat}
    {f : Bool} {o : LocalOrder}
    (nodup : (p ++ s.reserve t false :: s.reserve t true :: q).Nodup)
    (cross : p ++ s.reserve t false :: s.reserve t true :: q =
      prior ++ (o.word t s f ++ later)) :
    ∃ returns, p = prior ∧ q = returns ++ later ∧ ∀ j, s.release t j ∈ returns := by
  have same (l r : List Event) (shape : l ++ s.reserve t false :: r =
      prior ++ (o.word t s f ++ later)) := unique_split_at nodup (cross.trans shape.symm)
  cases f <;> cases o
  · have h := (same prior (s.release t false :: s.reserve t true :: s.release t true :: later) rfl).2
    simp [Stage.reserve, Stage.release] at h
  · have h := same prior (s.reserve t true :: s.release t false :: s.release t true :: later) rfl
    exact ⟨[s.release t false, s.release t true], h.1, (List.cons.inj h.2).2,
      fun j => by cases j <;> simp⟩
  · have h := same prior (s.reserve t true :: s.release t true :: s.release t false :: later) rfl
    exact ⟨[s.release t true, s.release t false], h.1, (List.cons.inj h.2).2,
      fun j => by cases j <;> simp⟩
  · have h := (same (prior ++ [s.reserve t true, s.release t true])
      (s.release t false :: later) (by simp [LocalOrder.word, List.append_assoc])).2
    simp [Stage.reserve, Stage.release] at h
  · have h := (same (prior ++ [s.reserve t true])
      (s.release t true :: s.release t false :: later) (by simp [LocalOrder.word, List.append_assoc])).2
    simp [Stage.reserve, Stage.release] at h
  · have h := (same (prior ++ [s.reserve t true])
      (s.release t false :: s.release t true :: later) (by simp [LocalOrder.word, List.append_assoc])).2
    simp [Stage.reserve, Stage.release] at h

private theorem reserve_crossing_cut {pre suffix : List Stage} {s : Stage} {helper : List Charge}
    {cap : Charge} {p q : List Event}
    (legal : Legal (pre ++ s :: suffix) helper cap
      (p ++ s.reserve pre.length false :: s.reserve pre.length true :: q)) :
    helperPart p <+: namedHelper 0 helper ∧ load (helperPart p) + (s.a + s.b) ≤ cap ∧
      ∀ jobStage ∈ s :: suffix, ∀ j : Bool, ∃ i, jobStage.release i j ∈ basePart q := by
  obtain ⟨⟨plan, hst, hb⟩, hh, admit⟩ := legal
  obtain ⟨prior, later, f, o, rfl, hprior, hlater⟩ := scheduled_split hst
  have len : prior.length = pre.length := by
    simpa only [List.length_map] using congrArg List.length hprior
  have cross : basePart p ++ s.reserve pre.length false :: s.reserve pre.length true :: basePart q =
      baseWord 0 prior ++ (o.word pre.length s f ++ baseWord (pre.length + 1) later) := by
    simpa only [basePart_append, Stage.reserve, basePart_base_cons, baseWord, base_append,
      Nat.zero_add, len, ScheduledStage.stage, ScheduledStage.first, ScheduledStage.order] using hb
  have nodup : (basePart p ++ s.reserve pre.length false ::
      s.reserve pre.length true :: basePart q).Nodup := by
    have projected : (basePart (p ++ s.reserve pre.length false ::
        s.reserve pre.length true :: q)).Nodup :=
      hb.symm ▸ base_nodup 0 (prior ++ ⟨s, f, o⟩ :: later)
    simpa only [basePart_append, Stage.reserve, basePart_base_cons] using projected
  obtain ⟨returns, heads, tails, mem⟩ := base_at_reserve_crossing nodup cross
  have hcap := admit (p ++ [s.reserve pre.length false, s.reserve pre.length true]) ⟨q, by simp⟩
  have he : basePart (p ++ [s.reserve pre.length false, s.reserve pre.length true]) =
      basePart p ++ [s.reserve pre.length false, s.reserve pre.length true] := by
    rw [basePart_append]
    rfl
  have hl : helperPart (p ++ [s.reserve pre.length false, s.reserve pre.length true]) = helperPart p := by
    rw [helperPart_append]
    simp only [Stage.reserve, helperPart_base_cons]
    exact List.append_nil _
  refine ⟨⟨helperPart q, ?_⟩, ?_, ?_⟩
  · simpa only [helperPart_append, Stage.reserve, helperPart_base_cons] using hh
  · rw [load_parts, he, hl, heads, load_append, base_total, zero_add] at hcap
    simpa [Stage.reserve, Stage.amount, Event.charge, add_comm, add_left_comm] using hcap
  · intro stage h j
    rcases List.mem_cons.mp h with rfl | h
    · rw [tails]
      exact ⟨pre.length, List.mem_append_left _ (mem j)⟩
    · obtain ⟨i, hi⟩ := some_release_mem (t := pre.length + 1) (hlater.symm ▸ h) j
      exact ⟨i, tails.symm ▸ List.mem_append_right returns hi⟩

private theorem same_prefix_ending {p q word : List Event} {h : Event} (no : word.Nodup)
    (hp : p ++ [h] <+: word) (hq : q ++ [h] <+: word) : p = q := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  have a : p ++ h :: u = word := by simpa [List.append_assoc] using hu
  have b : q ++ h :: v = word := by simpa [List.append_assoc] using hv
  exact (unique_split_at (a.symm ▸ no) (a.trans b.symm)).1

private theorem crossing_return_affordable {stages : List Stage} {helper : List Charge} {cap : Charge}
    {s : Stage} {t : Nat} {j : Bool} {wanted pre tail : List Event} {k : Nat} {z : Charge}
    (hp : wanted ++ [.helper k z] <+: namedHelper 0 helper)
    (legal : Legal stages helper cap (pre ++ .helper k z :: s.release t j :: tail)) :
    load (wanted ++ [.helper k z]) + s.amount j ≤ cap := by
  obtain ⟨⟨plan, _, hb⟩, hh, admit⟩ := legal
  have actual : helperPart pre ++ Event.helper k z :: helperPart tail = namedHelper 0 helper := by
    simpa only [helperPart_append, Stage.release, helperPart_base_cons, helperPart_helper_cons] using hh
  have namedCut : helperPart pre = wanted :=
    same_prefix_ending (helper_nodup 0 helper) ⟨helperPart tail, by simpa [List.append_assoc] using actual⟩ hp
  have baseCut : basePart pre ++ s.release t j :: basePart tail = baseWord 0 plan := by
    simpa only [basePart_append, Stage.release, basePart_base_cons, basePart_helper_cons] using hb
  have hbase := load_before_release baseCut
  have atCut := admit (pre ++ [.helper k z]) ⟨s.release t j :: tail, by simp⟩
  have hb' : basePart (pre ++ [.helper k z]) = basePart pre := by
    rw [basePart_append]
    exact List.append_nil _
  have hh' : helperPart (pre ++ [.helper k z]) = wanted ++ [.helper k z] := by
    rw [helperPart_append, namedCut]
    rfl
  rw [load_parts, hb', hh'] at atCut
  exact le_trans (add_le_add_right hbase _) (by simpa [add_comm] using atCut)

/-! ## Necessity and the exact criterion -/

/-- A legal route must pay for every helper/return exchange forced by the
reserve exchange of each changed stage. This extracts one common helper
prefix for the activation and overlap tests of that stage. -/
theorem stageWitnesses_of_connected {stages : List Stage} {helper : List Charge} {cap : Charge}
    {source target : Nat → Bool}
    (connected : Connected stages helper cap (endpoint stages helper source) (endpoint stages helper target)) :
    StagesCredited stages helper cap source target := by
  intro pre s tail stageEq changed
  subst stages
  obtain ⟨sourceLegal, targetLegal, route⟩ := connected
  have baseSafe := ((endpoint_legal_iff _ _ _ _).mp sourceLegal).1
  let a := s.reserve pre.length false
  let b := s.reserve pre.length true
  have view (ori : Nat → Bool)
      (legal : Legal (pre ++ s :: tail) helper cap (endpoint (pre ++ s :: tail) helper ori)) :
      pairView a b (endpoint (pre ++ s :: tail) helper ori) =
        if ori pre.length then [b, a] else [a, b] := by
    have h := endpoint_reserve_view pre tail s helper ori legal
    cases eq : ori pre.length
    · simpa [eq, a, b] using h
    · rw [pairView_comm a b]
      simpa [eq, a, b] using h
  have changedView : pairView a b (endpoint (pre ++ s :: tail) helper source) ≠
      pairView a b (endpoint (pre ++ s :: tail) helper target) := by
    rw [view source sourceLegal, view target targetLegal]
    cases hs : source pre.length <;> cases ht : target pre.length <;>
      simp_all [a, b, Stage.reserve]
  obtain ⟨before, after, reaching, legal⟩ := required_exchange route changedView
  obtain ⟨parked, overlap, returns⟩ := reserve_crossing_cut legal
  refine stageWitness_iff_named.mpr ⟨helperPart before, parked, ?_, overlap⟩
  intro p hp
  have perJob (jobStage : Stage) (jobMem : jobStage ∈ s :: tail) (j : Bool) :
      load p + jobStage.amount j ≤ cap := by
    by_cases empty : p = []
    · have mem : jobStage ∈ pre ++ s :: tail := List.mem_append_right pre jobMem
      simpa [empty] using (stagePeak_le_iff.mp baseSafe).2 jobStage mem j
    · let e := p.getLast empty
      have eMem : e ∈ p := List.getLast_mem empty
      have helperMem : e ∈ namedHelper 0 helper := List.IsPrefix.mem eMem (hp.trans parked)
      obtain ⟨k, z, _, name⟩ := helper_mem_ordinal helperMem
      obtain ⟨i, retMem⟩ := returns jobStage jobMem j
      let ret := jobStage.release i j
      have bv := legal.1
      obtain ⟨plan, planStages, planWord⟩ := bv
      have retInPlan : ret ∈ baseWord 0 plan := by
        rw [← planWord]
        simp only [basePart_append, a, b, Stage.reserve, basePart_base_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ retMem))
      have retAtSource := base_mem_of_same_stages
        (planStages.trans (serialPlan_stages source 0 (pre ++ s :: tail)).symm) retInPlan
      have sourceOrder : pairView e ret (endpoint (pre ++ s :: tail) helper source) = [ret, e] := by
        rw [pairView_comm e ret]
        exact pairView_order sourceLegal.nodup retAtSource helperMem
      have cutOrder : pairView e ret (before ++ a :: b :: after) = [e, ret] :=
        pairView_order legal.nodup (List.mem_of_mem_filter (List.IsPrefix.mem eMem hp))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_filter retMem)))
      have differs : pairView e ret (endpoint (pre ++ s :: tail) helper source) ≠
          pairView e ret (before ++ a :: b :: after) := by
        rw [sourceOrder, cutOrder, name]
        simp [ret, Stage.release]
      obtain ⟨returnPre, returnTail, _, crossReturn⟩ := required_exchange reaching differs
      have eq : p.dropLast ++ [Event.helper k z] = p := by
        rw [← name]
        exact List.dropLast_concat_getLast empty
      rw [name] at crossReturn
      have hPrefix : p.dropLast ++ [Event.helper k z] <+: namedHelper 0 helper :=
        eq.symm ▸ hp.trans parked
      simpa only [eq] using crossing_return_affordable hPrefix crossReturn
  rw [add_comm, ← le_sub_iff_add_le, stagePeak_le_iff]
  have hself := perJob s (List.mem_cons_self ..) false
  have hload : load p ≤ cap := (le_add_of_nonneg_right (s.amount_nonneg false)).trans hself
  exact ⟨le_sub_iff_add_le.mpr (by simpa using hload), fun j hj k =>
    le_sub_iff_add_le.mpr (by simpa [add_comm] using perJob j hj k)⟩

/-- Exact ordered-stage criterion for the legal named adjacent-exchange graph.
It includes common endpoint admission and a single actual index per flipped
stage. The index tests every earlier helper cut against the entire suffix. -/
theorem connected_iff_stageWitnesses (stages : List Stage) (helper : List Charge) (cap : Charge)
    (source target : Nat → Bool) :
    Connected stages helper cap (endpoint stages helper source) (endpoint stages helper target) ↔
      stagePeak stages ≤ cap ∧ prefixPeak helper ≤ cap ∧ StagesCredited stages helper cap source target := by
  constructor
  · intro h
    obtain ⟨baseSafe, helperSafe⟩ := (endpoint_legal_iff _ _ _ _).mp h.1
    exact ⟨baseSafe, helperSafe, stageWitnesses_of_connected h⟩
  · rintro ⟨baseSafe, helperSafe, witnesses⟩
    exact connected_of_stageWitnesses baseSafe helperSafe witnesses

end Minerva.Experiments.RunKoszul.OrderedStageCredit

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.prefixPeak_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.prefixPeak_le_iff

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.endpoint_legal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.endpoint_legal_iff

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.flip_serial_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.flip_serial_stage

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.connected_of_stageWitnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.connected_of_stageWitnesses

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.stageWitnesses_of_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.stageWitnesses_of_connected

/-- info: 'Minerva.Experiments.RunKoszul.OrderedStageCredit.connected_iff_stageWitnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.OrderedStageCredit.connected_iff_stageWitnesses

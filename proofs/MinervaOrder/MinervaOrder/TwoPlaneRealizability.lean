/-
Two-plane realizability over the split testimony machine (S813
intake).

The S809 machine carries one plane: receipt and application delivery
coincide, and the R-190 charter records the debt that the shipped
stack does not. This module splits the plane. Every station carries a
receipt cut (`observed`, the citation high-water the shipped
`Producer::observe` accumulates) above an application-delivery cut
(`delivered`, the cut the shipped `Ideal` releases), with the exact
have-set (`held`) between them. Minting stamps the author's receipt
cut as the new event's testimony; object receipt joins testimony into
the receipt plane with no gap-free discipline; application delivery
keeps the causal gate and is fed only by held receipts; reports carry
a plane tag and claim a lower bound on the named plane.

The reachability invariant carries twelve clauses. Three are the
two-plane skeleton: the delivery cut never passes the receipt cut,
delivery closes under evidence-fixed testimony, and every delivered
index is a held object receipt, so "applied" implies "object
received" while "receipt-covered" implies neither. The receipt-plane
closure clause is the citation-ancestry lemma: a citation
high-water cannot shed the dependencies the cited event carried, with
no gap-free reception spent in the proof.

The model audit is the point. Its recorded fold joins hypothetical
application-delivery report thresholds with the latest witnessed testimony per peer.
Read against the receipt plane it is sound (`mixedRow_le_observed`,
even with receipt-plane reports joined in). Read against the delivery
plane it is not merely incomplete but false: on a two-station carrier
the fold's roster meet claims a cut no roster station has applied in
the run at hand (`fold_meet_overclaims_delivery`), because event
testimony speaks the plane its author received on, not the plane any
station applied on. The repaired delivery extractor keeps only
report rows and closes them under retained testimony; on the
context-synergy carrier the closed rows are attained exactly by one
same-evidence run (`closedDeliveryRows_min_replay`), so the repaired
fold is evidence-complete there while the raw report row is not. The
same carrier shows plane coupling: a delivery-plane report seeds the
receipt plane through `delivered <= observed`, so the plane-blind
mixed fold is incomplete even for its own sound plane.

Non-claims. Shipped `Stability` reports a durably retained application-delivery
cut, but its untyped door neither tags that plane nor establishes the model's
`delivered <= observed` bridge. Therefore the model's delivery-report theorems
do not transfer to that production report source without a typed adapter. No
general minimum-replay theorem is stated for either
plane: the canonical hidden-testimony envelope, the C1-C5 endpoint
closure as a least fixed point, and the joint two-plane minimum are
the owed next slices, with the S811 Horn kernel the intended carrier
for the closure. The FPLS receipt-to-delivery bridge is landed in
`TwoPlaneBridge.lean` (S816 intake): the exact premise is the
closed floor, not the seven clauses. Authoring does not advance the author's delivery cut
;
the `F1`-yes bypass and derived observer schedules (`F3`) are not
modeled. Reports are lower-bound atoms only. These declarations
prove no property of the shipped Rust mechanisms; the Rust suite
pins the same boundary on the shipped doors
(`minerva/src/metis/tests/history/plane_audit.rs`), and this file is the
authority on quantifier scope at arbitrary size.
-/
import MinervaOrder.FrontierRealizability

namespace MinervaOrder
namespace TwoPlaneRealizability

open FrontierRealizability (Cut cjoin czero le_cjoin_left le_cjoin_right
  cjoin_le czero_le EvidenceFiber Sound ECR FCR MinReplay frontier
  minReplay_ecr)

/-! ## The two planes

One name per plane, fixed here once: `receipt` is the plane
`Producer::observe` accumulates (citation coverage), `delivery` is
the plane the `Ideal` releases (application delivery). Every report
names the plane it bounds. -/

/-- One of the two monotone state planes of a station. -/
inductive Plane where
  /-- The receipt plane: the citation high-water of observed
  testimony. -/
  | receipt : Plane
  /-- The application-delivery plane: the causally released cut. -/
  | delivery : Plane
deriving DecidableEq

/-! ## The split testimony machine

The operational layer, two-plane conventions. Minting
stamps the author's whole receipt cut into the new event's testimony
with the own coordinate incremented, so testimony speaks the receipt
plane. Object receipt joins the testimony into the recipient's
receipt cut and records the identity in the have-set; there is no
gap-free discipline at receipt. Application delivery is the causal
gate over the delivery plane, enabled only for held receipts.
Authoring leaves the author's delivery cut alone (fork `F1`-no).
Reports are truthful plane-tagged lower-bound claims on a mail plane
that absorbs duplication and reordering; receipt of a report consumes
nothing. -/

section Machine

variable {P : Type*} [DecidableEq P]

/-- One machine action. -/
inductive Act (P : Type*) where
  /-- Station `a` authors its next event. -/
  | mint (a : P) : Act P
  /-- Station `s` receives the object of event `(a, k)`. -/
  | receive (s a : P) (k : ℕ) : Act P
  /-- Station `s` delivers held event `(a, k)` to its application. -/
  | deliver (s a : P) (k : ℕ) : Act P
  /-- Station `s` emits the report "my `pl` cut dominates `v`"
  toward `d`. -/
  | send (s d : P) (pl : Plane) (v : Cut P) : Act P
  /-- Station `d` receives a report from `s`. Mail is not consumed. -/
  | recv (d s : P) (pl : Plane) (v : Cut P) : Act P

/-- The global machine state. -/
structure Config (P : Type*) where
  /-- Events authored so far, per author. Indices are gap-free from 1. -/
  minted : P → ℕ
  /-- The testimony vector of event `(a, k)`. Junk above `minted a`. -/
  dep : P → ℕ → Cut P
  /-- Each station's receipt cut: the join of received testimony,
  self-inclusive at the author. A citation high-water, not a
  have-set. -/
  observed : P → Cut P
  /-- Each station's application-delivery cut. -/
  delivered : P → Cut P
  /-- The exact have-set: which event objects each station has
  received. -/
  held : P → P → ℕ → Bool
  /-- Reports in flight: source, destination, plane, threshold. -/
  mail : List (P × P × Plane × Cut P)

/-- The plane projection of one station's state. -/
def planeCut (c : Config P) : Plane → P → Cut P
  | .receipt => c.observed
  | .delivery => c.delivered

/-- The initial state: nothing authored, received, delivered, or
sent. -/
def init (P : Type*) : Config P :=
  { minted := fun _ => 0
    dep := fun _ _ => czero P
    observed := fun _ => czero P
    delivered := fun _ => czero P
    held := fun _ _ _ => false
    mail := [] }

/-- The cut a mint stamps as the new event's testimony: the author's
receipt cut with its own coordinate incremented. Testimony speaks
the receipt plane. -/
def mintKnow (c : Config P) (a : P) : Cut P :=
  fun b => if b = a then c.observed a a + 1 else c.observed a b

theorem observed_le_mintKnow (c : Config P) (a : P) :
    c.observed a ≤ mintKnow c a := by
  intro x
  unfold mintKnow
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx]

/-- The enabling preconditions: minting is free, object receipt needs
only an authored index (no contiguity), delivery has the causal
gate's shape over the delivery plane and requires the held object,
a report claims at most the sender's named plane, receipt of a
report requires a matching sent report. -/
def Enabled (c : Config P) : Act P → Prop
  | .mint _ => True
  | .receive _ a k => 1 ≤ k ∧ k ≤ c.minted a
  | .deliver s a k =>
      c.held s a k = true ∧ k = c.delivered s a + 1 ∧
        ∀ b, b ≠ a → c.dep a k b ≤ c.delivered s b
  | .send s _ pl v => ∀ b, v b ≤ planeCut c pl s b
  | .recv d s pl v => (s, d, pl, v) ∈ c.mail

/-- The transition function. Minting stamps the incremented receipt
cut as the event's testimony and advances the author's receipt plane
alone; object receipt joins testimony into the receipt plane and
marks the have-set; delivery joins testimony into the delivery
plane. -/
def apply (c : Config P) : Act P → Config P
  | .mint a =>
      { c with
        minted := fun b => if b = a then c.minted a + 1 else c.minted b
        dep := fun b k =>
          if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k
        observed := fun b =>
          if b = a then mintKnow c a else c.observed b }
  | .receive s a k =>
      { c with
        observed := fun b =>
          if b = s then cjoin (c.observed s) (c.dep a k)
          else c.observed b
        held := fun t b j =>
          if t = s ∧ b = a ∧ j = k then true else c.held t b j }
  | .deliver s a k =>
      { c with
        delivered := fun b =>
          if b = s then cjoin (c.delivered s) (c.dep a k)
          else c.delivered b }
  | .send s d pl v => { c with mail := (s, d, pl, v) :: c.mail }
  | .recv _ _ _ _ => c

/-- The state after a finite action list. -/
def runOn (c : Config P) : List (Act P) → Config P
  | [] => c
  | act :: tr => runOn (apply c act) tr

/-- A finite action list is legal from a state when every action is
enabled where it occurs. -/
def Legal (c : Config P) : List (Act P) → Prop
  | [] => True
  | act :: tr => Enabled c act ∧ Legal (apply c act) tr

instance decidableEnabled [Fintype P] (c : Config P) :
    (act : Act P) → Decidable (Enabled c act)
  | .mint _ => .isTrue trivial
  | .receive _ _ _ => by unfold Enabled; exact inferInstance
  | .deliver _ _ _ => by unfold Enabled; exact inferInstance
  | .send _ _ _ _ => by unfold Enabled; exact inferInstance
  | .recv _ _ _ _ => by unfold Enabled; exact inferInstance

instance decidableLegal [Fintype P] :
    ∀ (c : Config P) (tr : List (Act P)), Decidable (Legal c tr)
  | _, [] => .isTrue trivial
  | c, act :: tr =>
      have : Decidable (Legal (apply c act) tr) :=
        decidableLegal (apply c act) tr
      by unfold Legal; exact inferInstance

/-! ### Growth facts

Both planes and the authored counts grow along every action list, an
event's testimony is frozen once minted, and the have-set only
gains. These need no legality. -/

theorem observed_le_apply (c : Config P) (act : Act P) (s : P) :
    c.observed s ≤ (apply c act).observed s := by
  intro x
  cases act with
  | mint a =>
      show c.observed s x
        ≤ (if s = a then mintKnow c a else c.observed s) x
      by_cases hs : s = a
      · subst hs
        simpa using observed_le_mintKnow c s x
      · simp [hs]
  | receive t a k =>
      show c.observed s x ≤
        (if s = t then cjoin (c.observed t) (c.dep a k)
          else c.observed s) x
      by_cases hs : s = t
      · subst hs
        simpa using le_cjoin_left (c.observed s) (c.dep a k) x
      · simp [hs]
  | deliver _ _ _ => exact le_rfl
  | send _ _ _ _ => exact le_rfl
  | recv _ _ _ _ => exact le_rfl

theorem observed_le_runOn (c : Config P) (tr : List (Act P)) (s : P) :
    c.observed s ≤ (runOn c tr).observed s := by
  induction tr generalizing c with
  | nil => exact le_rfl
  | cons act tr ih =>
      exact le_trans (observed_le_apply c act s) (ih (apply c act))

theorem delivered_le_apply (c : Config P) (act : Act P) (s : P) :
    c.delivered s ≤ (apply c act).delivered s := by
  intro x
  cases act with
  | deliver t a k =>
      show c.delivered s x ≤
        (if s = t then cjoin (c.delivered t) (c.dep a k)
          else c.delivered s) x
      by_cases hs : s = t
      · subst hs
        simpa using le_cjoin_left (c.delivered s) (c.dep a k) x
      · simp [hs]
  | mint _ => exact le_rfl
  | receive _ _ _ => exact le_rfl
  | send _ _ _ _ => exact le_rfl
  | recv _ _ _ _ => exact le_rfl

theorem delivered_le_runOn (c : Config P) (tr : List (Act P)) (s : P) :
    c.delivered s ≤ (runOn c tr).delivered s := by
  induction tr generalizing c with
  | nil => exact le_rfl
  | cons act tr ih =>
      exact le_trans (delivered_le_apply c act s) (ih (apply c act))

theorem planeCut_le_apply (c : Config P) (act : Act P) (pl : Plane)
    (s : P) : planeCut c pl s ≤ planeCut (apply c act) pl s := by
  cases pl
  · exact observed_le_apply c act s
  · exact delivered_le_apply c act s

theorem planeCut_le_runOn (c : Config P) (tr : List (Act P))
    (pl : Plane) (s : P) :
    planeCut c pl s ≤ planeCut (runOn c tr) pl s := by
  cases pl
  · exact observed_le_runOn c tr s
  · exact delivered_le_runOn c tr s

theorem minted_le_apply (c : Config P) (act : Act P) (a : P) :
    c.minted a ≤ (apply c act).minted a := by
  cases act with
  | mint b =>
      show c.minted a ≤ if a = b then c.minted b + 1 else c.minted a
      by_cases ha : a = b
      · subst ha; simp
      · simp [ha]
  | receive _ _ _ => exact le_rfl
  | deliver _ _ _ => exact le_rfl
  | send _ _ _ _ => exact le_rfl
  | recv _ _ _ _ => exact le_rfl

theorem minted_le_runOn (c : Config P) (tr : List (Act P)) (a : P) :
    c.minted a ≤ (runOn c tr).minted a := by
  induction tr generalizing c with
  | nil => exact le_rfl
  | cons act tr ih =>
      exact le_trans (minted_le_apply c act a) (ih (apply c act))

theorem dep_apply_eq (c : Config P) (act : Act P) {a : P} {k : ℕ}
    (hk : k ≤ c.minted a) : (apply c act).dep a k = c.dep a k := by
  cases act with
  | mint b =>
      show (if a = b ∧ k = c.minted b + 1 then mintKnow c b else c.dep a k)
        = c.dep a k
      have hfree : ¬ (a = b ∧ k = c.minted b + 1) := by
        rintro ⟨rfl, rfl⟩
        omega
      rw [if_neg hfree]
  | receive _ _ _ => rfl
  | deliver _ _ _ => rfl
  | send _ _ _ _ => rfl
  | recv _ _ _ _ => rfl

theorem dep_runOn_eq (c : Config P) (tr : List (Act P)) {a : P} {k : ℕ}
    (hk : k ≤ c.minted a) : (runOn c tr).dep a k = c.dep a k := by
  induction tr generalizing c with
  | nil => rfl
  | cons act tr ih =>
      rw [runOn, ih (apply c act) (le_trans hk (minted_le_apply c act a)),
        dep_apply_eq c act hk]

/-! ### The reachability invariant

Twelve clauses carried by every legal run from a well-formed state.
The receipt-plane closure clause is the citation-ancestry lemma of
the report: a high-water covers the whole testimony of what it
cites, with no gap-free reception spent. The delivery-plane clauses
carry the causal gate's content: delivery closure, the plane order
`delivered <= observed`, and delivered-implies-held. -/

/-- The reachability invariant. -/
structure WF (c : Config P) : Prop where
  /-- Authorship is receipt-plane self-coverage: the own coordinate
  counts exactly the authored events. -/
  observed_self_exact : ∀ a, c.observed a a = c.minted a
  /-- No receipt cut runs past an authored count. -/
  no_future : ∀ s a, c.observed s a ≤ c.minted a
  /-- The plane order: delivery never passes receipt. -/
  delivered_le_observed : ∀ s, c.delivered s ≤ c.observed s
  /-- An event's testimony carries its own index at the author. -/
  dep_own : ∀ a k, 1 ≤ k → k ≤ c.minted a → c.dep a k a = k
  /-- Testimony references only authored events. -/
  dep_bounded : ∀ a k, 1 ≤ k → k ≤ c.minted a →
    ∀ b, c.dep a k b ≤ c.minted b
  /-- Testimony vectors are dependency-closed cuts. -/
  dep_closed : ∀ a k, 1 ≤ k → k ≤ c.minted a →
    ∀ b j, 1 ≤ j → j ≤ c.dep a k b → c.dep b j ≤ c.dep a k
  /-- Citation ancestry: a receipt cut dominates the testimony of
  every index it covers, received or not. -/
  observed_closed : ∀ s a k, 1 ≤ k → k ≤ c.observed s a →
    c.dep a k ≤ c.observed s
  /-- A delivery cut dominates the testimony of every event it
  carries. -/
  delivered_closed : ∀ s a k, 1 ≤ k → k ≤ c.delivered s a →
    c.dep a k ≤ c.delivered s
  /-- The have-set records only authored events. -/
  held_minted : ∀ s a k, c.held s a k = true →
    1 ≤ k ∧ k ≤ c.minted a
  /-- A held object's testimony is already inside the receipt cut. -/
  held_observed : ∀ s a k, c.held s a k = true →
    c.dep a k ≤ c.observed s
  /-- Delivery implies object receipt: every delivered index is
  held. -/
  delivered_held : ∀ s a k, 1 ≤ k → k ≤ c.delivered s a →
    c.held s a k = true
  /-- Every report in flight is truthful at its source, on its named
  plane. -/
  mail_true : ∀ m ∈ c.mail, ∀ x,
    (m.2.2.2 : Cut P) x ≤ planeCut c m.2.2.1 m.1 x

omit [DecidableEq P] in
theorem wf_init : WF (init P) := by
  refine ⟨fun _ => rfl, fun _ _ => le_rfl, fun _ => le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a k hk1 hk
    exact absurd (le_trans hk1 hk) (by simp [init])
  · intro a k hk1 hk _
    exact absurd (le_trans hk1 hk) (by simp [init])
  · intro a k hk1 hk _ _ _ _
    exact absurd (le_trans hk1 hk) (by simp [init])
  · intro s a k hk1 hk
    exact absurd (le_trans hk1 hk) (by simp [init, czero])
  · intro s a k hk1 hk
    exact absurd (le_trans hk1 hk) (by simp [init, czero])
  · intro s a k h
    exact absurd h (by simp [init])
  · intro s a k h
    exact absurd h (by simp [init])
  · intro s a k hk1 hk
    exact absurd (le_trans hk1 hk) (by simp [init, czero])
  · intro m hm
    exact absurd hm (by simp [init])

private theorem wf_mint {c : Config P} (h : WF c) (a : P) :
    WF (apply c (.mint a)) := by
  have know_self : mintKnow c a a = c.minted a + 1 := by
    simp [mintKnow, h.observed_self_exact a]
  have know_other : ∀ b, b ≠ a → mintKnow c a b = c.observed a b := by
    intro b hb
    simp [mintKnow, hb]
  -- Every event the stamped cut carries has testimony below it.
  have know_closed : ∀ b j, 1 ≤ j → j ≤ mintKnow c a b →
      ¬ (b = a ∧ j = c.minted a + 1) → c.dep b j ≤ mintKnow c a := by
    intro b j hj hjb hfree
    by_cases hb : b = a
    · rw [hb] at hjb hfree ⊢
      have hjm : j ≤ c.minted a := by
        rw [know_self] at hjb
        rcases Nat.lt_or_ge j (c.minted a + 1) with hlt | hge
        · exact Nat.lt_succ_iff.mp hlt
        · exact absurd ⟨rfl, le_antisymm hjb hge⟩ hfree
      have hjo : j ≤ c.observed a a := by
        rw [h.observed_self_exact a]
        exact hjm
      exact le_trans (h.observed_closed a a j hj hjo)
        (observed_le_mintKnow c a)
    · rw [know_other b hb] at hjb
      exact le_trans (h.observed_closed a b j hj hjb)
        (observed_le_mintKnow c a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    show (if b = a then mintKnow c a else c.observed b) b
      = if b = a then c.minted a + 1 else c.minted b
    by_cases hb : b = a
    · rw [if_pos hb, if_pos hb, hb, know_self]
    · rw [if_neg hb, if_neg hb]
      exact h.observed_self_exact b
  · intro s b
    show (if s = a then mintKnow c a else c.observed s) b
      ≤ if b = a then c.minted a + 1 else c.minted b
    by_cases hb : b = a
    · rw [if_pos hb, hb]
      by_cases hs : s = a
      · rw [if_pos hs, know_self]
      · rw [if_neg hs]
        exact Nat.le_succ_of_le (h.no_future s a)
    · rw [if_neg hb]
      by_cases hs : s = a
      · rw [if_pos hs, know_other b hb]
        exact h.no_future a b
      · rw [if_neg hs]
        exact h.no_future s b
  · intro s x
    show c.delivered s x
      ≤ (if s = a then mintKnow c a else c.observed s) x
    by_cases hs : s = a
    · rw [if_pos hs, hs]
      exact le_trans (h.delivered_le_observed a x)
        (observed_le_mintKnow c a x)
    · rw [if_neg hs]
      exact h.delivered_le_observed s x
  · intro b k hk hkm
    have hkm' : k ≤ if b = a then c.minted a + 1 else c.minted b := hkm
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k) b
      = k
    by_cases hnew : b = a ∧ k = c.minted a + 1
    · rw [if_pos hnew, hnew.1, know_self, hnew.2]
    · rw [if_neg hnew]
      have hkm'' : k ≤ c.minted b := by
        by_cases hb : b = a
        · rw [if_pos hb] at hkm'
          rw [hb]
          rcases Nat.lt_or_ge k (c.minted a + 1) with hlt | hge
          · exact Nat.lt_succ_iff.mp hlt
          · exact absurd ⟨hb, le_antisymm hkm' hge⟩ hnew
        · rwa [if_neg hb] at hkm'
      exact h.dep_own b k hk hkm''
  · intro b k hk hkm x
    have hkm' : k ≤ if b = a then c.minted a + 1 else c.minted b := hkm
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k) x
      ≤ if x = a then c.minted a + 1 else c.minted x
    by_cases hnew : b = a ∧ k = c.minted a + 1
    · rw [if_pos hnew]
      by_cases hx : x = a
      · rw [if_pos hx, hx, know_self]
      · rw [if_neg hx, know_other x hx]
        exact h.no_future a x
    · rw [if_neg hnew]
      have hkm'' : k ≤ c.minted b := by
        by_cases hb : b = a
        · rw [if_pos hb] at hkm'
          rw [hb]
          rcases Nat.lt_or_ge k (c.minted a + 1) with hlt | hge
          · exact Nat.lt_succ_iff.mp hlt
          · exact absurd ⟨hb, le_antisymm hkm' hge⟩ hnew
        · rwa [if_neg hb] at hkm'
      have hbound := h.dep_bounded b k hk hkm'' x
      by_cases hx : x = a
      · rw [if_pos hx]
        exact Nat.le_succ_of_le (hx ▸ hbound)
      · rw [if_neg hx]
        exact hbound
  · intro b k hk hkm y j hj hjy
    have hkm' : k ≤ if b = a then c.minted a + 1 else c.minted b := hkm
    have hjy' :
        j ≤ (if b = a ∧ k = c.minted a + 1 then mintKnow c a
          else c.dep b k) y := hjy
    show (if y = a ∧ j = c.minted a + 1 then mintKnow c a else c.dep y j)
      ≤ if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k
    by_cases hnew : b = a ∧ k = c.minted a + 1
    · rw [if_pos hnew] at hjy' ⊢
      by_cases hynew : y = a ∧ j = c.minted a + 1
      · rw [if_pos hynew]
      · rw [if_neg hynew]
        exact know_closed y j hj hjy' hynew
    · rw [if_neg hnew] at hjy' ⊢
      have hkm'' : k ≤ c.minted b := by
        by_cases hb : b = a
        · rw [if_pos hb] at hkm'
          rw [hb]
          rcases Nat.lt_or_ge k (c.minted a + 1) with hlt | hge
          · exact Nat.lt_succ_iff.mp hlt
          · exact absurd ⟨hb, le_antisymm hkm' hge⟩ hnew
        · rwa [if_neg hb] at hkm'
      have hyfree : ¬ (y = a ∧ j = c.minted a + 1) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (le_trans hjy' (h.dep_bounded b k hk hkm'' y))
          (by omega)
      rw [if_neg hyfree]
      exact h.dep_closed b k hk hkm'' y j hj hjy'
  · intro s b k hk hks
    have hks' :
        k ≤ (if s = a then mintKnow c a else c.observed s) b := hks
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k)
      ≤ if s = a then mintKnow c a else c.observed s
    by_cases hs : s = a
    · rw [if_pos hs] at hks' ⊢
      by_cases hnew : b = a ∧ k = c.minted a + 1
      · rw [if_pos hnew]
      · rw [if_neg hnew]
        exact know_closed b k hk hks' hnew
    · rw [if_neg hs] at hks' ⊢
      have hnew : ¬ (b = a ∧ k = c.minted a + 1) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (le_trans hks' (h.no_future s b)) (by omega)
      rw [if_neg hnew]
      exact h.observed_closed s b k hk hks'
  · intro s b k hk hks
    have hnew : ¬ (b = a ∧ k = c.minted a + 1) := by
      rintro ⟨rfl, rfl⟩
      exact absurd
        (le_trans hks
          (le_trans (h.delivered_le_observed s b) (h.no_future s b)))
        (by omega)
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k)
      ≤ c.delivered s
    rw [if_neg hnew]
    exact h.delivered_closed s b k hk hks
  · intro s b k hb
    have hb' : c.held s b k = true := hb
    exact ⟨(h.held_minted s b k hb').1,
      le_trans (h.held_minted s b k hb').2 (minted_le_apply c (.mint a) b)⟩
  · intro s b k hb
    have hb' : c.held s b k = true := hb
    have hnew : ¬ (b = a ∧ k = c.minted a + 1) := by
      rintro ⟨rfl, rfl⟩
      exact absurd (h.held_minted s b (c.minted b + 1) hb').2 (by omega)
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k)
      ≤ (if s = a then mintKnow c a else c.observed s)
    rw [if_neg hnew]
    by_cases hs : s = a
    · rw [if_pos hs]
      have hobs := h.held_observed s b k hb'
      rw [hs] at hobs
      exact le_trans hobs (observed_le_mintKnow c a)
    · rw [if_neg hs]
      exact h.held_observed s b k hb'
  · exact h.delivered_held
  · intro m hm x
    exact le_trans (h.mail_true m hm x)
      (planeCut_le_apply c (.mint a) m.2.2.1 m.1 x)

private theorem wf_receive {c : Config P} (h : WF c) {s a : P} {k : ℕ}
    (hen : Enabled c (.receive s a k)) :
    WF (apply c (.receive s a k)) := by
  obtain ⟨hk1, hkm⟩ := hen
  refine ⟨?_, ?_, ?_, h.dep_own, h.dep_bounded, h.dep_closed, ?_,
    h.delivered_closed, ?_, ?_, ?_, ?_⟩
  · intro b
    show (if b = s then cjoin (c.observed s) (c.dep a k)
      else c.observed b) b = c.minted b
    by_cases hb : b = s
    · rw [if_pos hb, hb]
      show max (c.observed s s) (c.dep a k s) = c.minted s
      have hle : c.dep a k s ≤ c.minted s := h.dep_bounded a k hk1 hkm s
      rw [h.observed_self_exact s] at *
      exact Nat.max_eq_left hle
    · rw [if_neg hb]
      exact h.observed_self_exact b
  · intro t b
    show (if t = s then cjoin (c.observed s) (c.dep a k)
      else c.observed t) b ≤ c.minted b
    by_cases ht : t = s
    · rw [if_pos ht]
      exact max_le (h.no_future s b) (h.dep_bounded a k hk1 hkm b)
    · rw [if_neg ht]
      exact h.no_future t b
  · intro t x
    exact le_trans (h.delivered_le_observed t x)
      (observed_le_apply c (.receive s a k) t x)
  · intro t b j hj hjt
    have hjt' :
        j ≤ (if t = s then cjoin (c.observed s) (c.dep a k)
          else c.observed t) b := hjt
    show c.dep b j ≤
      if t = s then cjoin (c.observed s) (c.dep a k) else c.observed t
    by_cases ht : t = s
    · rw [if_pos ht] at hjt' ⊢
      have hjt'' : j ≤ max (c.observed s b) (c.dep a k b) := hjt'
      -- The index was already covered, or it rides the new testimony.
      rcases le_max_iff.mp hjt'' with hold | hnew
      · exact le_trans (h.observed_closed s b j hj hold)
          (le_cjoin_left _ _)
      · exact le_trans (h.dep_closed a k hk1 hkm b j hj hnew)
          (le_cjoin_right _ _)
    · rw [if_neg ht] at hjt' ⊢
      exact h.observed_closed t b j hj hjt'
  · intro t b j hb
    have hb' :
        (if t = s ∧ b = a ∧ j = k then true else c.held t b j)
          = true := hb
    by_cases hcase : t = s ∧ b = a ∧ j = k
    · obtain ⟨rfl, rfl, rfl⟩ := hcase
      exact ⟨hk1, hkm⟩
    · rw [if_neg hcase] at hb'
      exact h.held_minted t b j hb'
  · intro t b j hb
    have hb' :
        (if t = s ∧ b = a ∧ j = k then true else c.held t b j)
          = true := hb
    show c.dep b j ≤
      (if t = s then cjoin (c.observed s) (c.dep a k) else c.observed t)
    by_cases hcase : t = s ∧ b = a ∧ j = k
    · obtain ⟨rfl, rfl, rfl⟩ := hcase
      rw [if_pos rfl]
      exact le_cjoin_right _ _
    · rw [if_neg hcase] at hb'
      exact le_trans (h.held_observed t b j hb')
        (observed_le_apply c (.receive s a k) t)
  · intro t b j hj hjt
    show (if t = s ∧ b = a ∧ j = k then true else c.held t b j) = true
    by_cases hcase : t = s ∧ b = a ∧ j = k
    · rw [if_pos hcase]
    · rw [if_neg hcase]
      exact h.delivered_held t b j hj hjt
  · intro m hm x
    exact le_trans (h.mail_true m hm x)
      (planeCut_le_apply c (.receive s a k) m.2.2.1 m.1 x)

private theorem wf_deliver {c : Config P} (h : WF c) {s a : P} {k : ℕ}
    (hen : Enabled c (.deliver s a k)) :
    WF (apply c (.deliver s a k)) := by
  obtain ⟨hheld, hcont, hcov⟩ := hen
  obtain ⟨hk1, hkm⟩ := h.held_minted s a k hheld
  refine ⟨h.observed_self_exact, h.no_future, ?_, h.dep_own,
    h.dep_bounded, h.dep_closed, h.observed_closed, ?_, h.held_minted,
    h.held_observed, ?_, ?_⟩
  · intro t x
    show (if t = s then cjoin (c.delivered s) (c.dep a k)
      else c.delivered t) x ≤ c.observed t x
    by_cases ht : t = s
    · rw [if_pos ht, ht]
      exact max_le (h.delivered_le_observed s x)
        (h.held_observed s a k hheld x)
    · rw [if_neg ht]
      exact h.delivered_le_observed t x
  · intro t b j hj hjt
    have hjt' :
        j ≤ (if t = s then cjoin (c.delivered s) (c.dep a k)
          else c.delivered t) b := hjt
    show c.dep b j ≤
      if t = s then cjoin (c.delivered s) (c.dep a k) else c.delivered t
    by_cases ht : t = s
    · rw [if_pos ht] at hjt' ⊢
      rcases le_max_iff.mp hjt' with hold | hnew
      · exact le_trans (h.delivered_closed s b j hj hold)
          (le_cjoin_left _ _)
      · exact le_trans (h.dep_closed a k hk1 hkm b j hj hnew)
          (le_cjoin_right _ _)
    · rw [if_neg ht] at hjt' ⊢
      exact h.delivered_closed t b j hj hjt'
  · intro t b j hj hjt
    have hjt' :
        j ≤ (if t = s then cjoin (c.delivered s) (c.dep a k)
          else c.delivered t) b := hjt
    show c.held t b j = true
    by_cases ht : t = s
    · rw [if_pos ht] at hjt'
      subst ht
      rcases le_max_iff.mp hjt' with hold | hnew
      · exact h.delivered_held t b j hj hold
      · by_cases hb : b = a
        · subst hb
          rw [h.dep_own b k hk1 hkm] at hnew
          rcases Nat.lt_or_ge j k with hlt | hge
          · refine h.delivered_held t b j hj ?_
            omega
          · have : j = k := le_antisymm hnew hge
            exact this ▸ hheld
        · refine h.delivered_held t b j hj ?_
          exact le_trans hnew (hcov b hb)
    · rw [if_neg ht] at hjt'
      exact h.delivered_held t b j hj hjt'
  · intro m hm x
    exact le_trans (h.mail_true m hm x)
      (planeCut_le_apply c (.deliver s a k) m.2.2.1 m.1 x)

private theorem wf_send {c : Config P} (h : WF c) {s d : P} {pl : Plane}
    {v : Cut P} (hen : Enabled c (.send s d pl v)) :
    WF (apply c (.send s d pl v)) := by
  refine ⟨h.observed_self_exact, h.no_future, h.delivered_le_observed,
    h.dep_own, h.dep_bounded, h.dep_closed, h.observed_closed,
    h.delivered_closed, h.held_minted, h.held_observed,
    h.delivered_held, ?_⟩
  intro m hm x
  rcases List.mem_cons.mp hm with rfl | hold
  · exact hen x
  · exact h.mail_true m hold x

theorem wf_apply {c : Config P} (h : WF c) {act : Act P}
    (hen : Enabled c act) : WF (apply c act) := by
  cases act with
  | mint a => exact wf_mint h a
  | receive s a k => exact wf_receive h hen
  | deliver s a k => exact wf_deliver h hen
  | send s d pl v => exact wf_send h hen
  | recv d s pl v => exact h

theorem wf_runOn {c : Config P} (h : WF c) {tr : List (Act P)}
    (hl : Legal c tr) : WF (runOn c tr) := by
  induction tr generalizing c with
  | nil => exact h
  | cons act tr ih => exact ih (wf_apply h hl.1) hl.2

/-! ### Derived operational facts

The operational-invariant layer, read off the invariant:
same-author testimony monotonicity, the author's high-water
authority, and delivery as a unit increment. -/

omit [DecidableEq P] in
/-- Same-author testimony monotonicity: a later event's testimony
dominates every earlier one from the same author. -/
theorem dep_mono {c : Config P} (h : WF c) {a : P} {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ c.minted a) :
    c.dep a j ≤ c.dep a k := by
  have hk1 : 1 ≤ k := le_trans hj hjk
  have hja : j ≤ c.dep a k a := by
    rw [h.dep_own a k hk1 hk]
    exact hjk
  exact h.dep_closed a k hk1 hk a j hj hja

omit [DecidableEq P] in
/-- Every receipt-plane coordinate is bounded by the author's own:
the author owns the global high-water. -/
theorem observed_le_author {c : Config P} (h : WF c) (s a : P) :
    c.observed s a ≤ c.observed a a := by
  rw [h.observed_self_exact a]
  exact h.no_future s a

/-- Application delivery is a unit increment: delivering `(a, k)`
changes only coordinate `a` of the delivery cut, to `k`. Citations
are preconditions, never a mechanism for raising other delivery
coordinates. -/
theorem deliver_unit_increment {c : Config P} (h : WF c) {s a : P}
    {k : ℕ} (hen : Enabled c (.deliver s a k)) (x : P) :
    (apply c (.deliver s a k)).delivered s x
      = if x = a then k else c.delivered s x := by
  obtain ⟨hheld, hcont, hcov⟩ := hen
  obtain ⟨hk1, hkm⟩ := h.held_minted s a k hheld
  show (if s = s then cjoin (c.delivered s) (c.dep a k)
    else c.delivered s) x = _
  rw [if_pos rfl]
  show max (c.delivered s x) (c.dep a k x) = _
  by_cases hx : x = a
  · subst hx
    rw [if_pos rfl, h.dep_own x k hk1 hkm]
    omega
  · rw [if_neg hx]
    exact Nat.max_eq_left (hcov x hx)

end Machine

/-! ## Observer evidence

The observer's evidence is its ordered local history: its own mints,
its object receipts with their testimony labels, its application
deliveries, its report emissions, and its report receipts. In the
two-plane vocabulary a `received` atom is an object receipt on the
receipt plane; a `report` atom is a plane-tagged remote claim; an
`applied` atom is the observer's own delivery (fork `F3`-explicit).
Perfect recall means equality of the whole list. -/

section Evidence

variable {P : Type*} [DecidableEq P]

/-- One observer-local history entry. -/
inductive Atom (P : Type*) where
  /-- The observer authored an event. -/
  | minted : Atom P
  /-- The observer received the object of event `(author, index)` and
  read its testimony vector. -/
  | received (author : P) (index : ℕ) (vector : Cut P) : Atom P
  /-- The observer delivered event `(author, index)` to its own
  application. -/
  | applied (author : P) (index : ℕ) (vector : Cut P) : Atom P
  /-- The observer received a plane-tagged report from `source`. -/
  | report (source : P) (plane : Plane) (threshold : Cut P) : Atom P
  /-- The observer emitted a plane-tagged report toward `target`. -/
  | sent (target : P) (plane : Plane) (threshold : Cut P) : Atom P

instance decidableEqAtom [Fintype P] : DecidableEq (Atom P) := fun x y =>
  match x, y with
  | .minted, .minted => .isTrue rfl
  | .received a k v, .received b l w =>
      decidable_of_iff (a = b ∧ k = l ∧ v = w) (by simp)
  | .applied a k v, .applied b l w =>
      decidable_of_iff (a = b ∧ k = l ∧ v = w) (by simp)
  | .report s pl v, .report t pl' w =>
      decidable_of_iff (s = t ∧ pl = pl' ∧ v = w) (by simp)
  | .sent d pl v, .sent e pl' w =>
      decidable_of_iff (d = e ∧ pl = pl' ∧ v = w) (by simp)
  | .minted, .received _ _ _ => .isFalse nofun
  | .minted, .applied _ _ _ => .isFalse nofun
  | .minted, .report _ _ _ => .isFalse nofun
  | .minted, .sent _ _ _ => .isFalse nofun
  | .received _ _ _, .minted => .isFalse nofun
  | .received _ _ _, .applied _ _ _ => .isFalse nofun
  | .received _ _ _, .report _ _ _ => .isFalse nofun
  | .received _ _ _, .sent _ _ _ => .isFalse nofun
  | .applied _ _ _, .minted => .isFalse nofun
  | .applied _ _ _, .received _ _ _ => .isFalse nofun
  | .applied _ _ _, .report _ _ _ => .isFalse nofun
  | .applied _ _ _, .sent _ _ _ => .isFalse nofun
  | .report _ _ _, .minted => .isFalse nofun
  | .report _ _ _, .received _ _ _ => .isFalse nofun
  | .report _ _ _, .applied _ _ _ => .isFalse nofun
  | .report _ _ _, .sent _ _ _ => .isFalse nofun
  | .sent _ _ _, .minted => .isFalse nofun
  | .sent _ _ _, .received _ _ _ => .isFalse nofun
  | .sent _ _ _, .applied _ _ _ => .isFalse nofun
  | .sent _ _ _, .report _ _ _ => .isFalse nofun

/-- The observer-visible face of one action. -/
def view (o : P) (c : Config P) : Act P → Option (Atom P)
  | .mint a => if a = o then some .minted else none
  | .receive s a k =>
      if s = o then some (.received a k (c.dep a k)) else none
  | .deliver s a k =>
      if s = o then some (.applied a k (c.dep a k)) else none
  | .send s d pl v => if s = o then some (.sent d pl v) else none
  | .recv d s pl v => if d = o then some (.report s pl v) else none

/-- The observer's evidence along a run: its local history under
perfect recall. -/
def evidence (o : P) (c : Config P) : List (Act P) → List (Atom P)
  | [] => []
  | act :: tr => (view o c act).toList ++ evidence o (apply c act) tr

/-- Only an observer report receipt emits a report atom. -/
theorem view_report {o : P} {c : Config P} {act : Act P} {s : P}
    {pl : Plane} {v : Cut P}
    (h : view o c act = some (.report s pl v)) :
    act = .recv o s pl v := by
  cases act with
  | mint a =>
      simp only [view] at h
      split at h <;> simp_all
  | receive t a k =>
      simp only [view] at h
      split at h <;> simp_all
  | deliver t a k =>
      simp only [view] at h
      split at h <;> simp_all
  | send t d pl' w =>
      simp only [view] at h
      split at h <;> simp_all
  | recv d t pl' w =>
      simp only [view] at h
      split at h
      · rename_i hd
        obtain ⟨rfl, rfl, rfl⟩ : t = s ∧ pl' = pl ∧ w = v := by
          simpa using h
        rw [hd]
      · simp_all

/-- Only an observer object receipt emits a received atom, and the
atom's vector is the event's testimony at that point. -/
theorem view_received {o : P} {c : Config P} {act : Act P} {a : P}
    {k : ℕ} {v : Cut P}
    (h : view o c act = some (.received a k v)) :
    act = .receive o a k ∧ v = c.dep a k := by
  cases act with
  | mint b =>
      simp only [view] at h
      split at h <;> simp_all
  | deliver t b l =>
      simp only [view] at h
      split at h <;> simp_all
  | send t d pl w =>
      simp only [view] at h
      split at h <;> simp_all
  | recv d t pl w =>
      simp only [view] at h
      split at h <;> simp_all
  | receive t b l =>
      simp only [view] at h
      split at h
      · rename_i ht
        obtain ⟨rfl, rfl, hv⟩ : b = a ∧ l = k ∧ c.dep b l = v := by
          simpa using h
        exact ⟨by rw [ht], hv.symm⟩
      · simp_all

/-- Only an observer delivery emits an applied atom, and the atom's
vector is the event's testimony at that point. -/
theorem view_applied {o : P} {c : Config P} {act : Act P} {a : P}
    {k : ℕ} {v : Cut P}
    (h : view o c act = some (.applied a k v)) :
    act = .deliver o a k ∧ v = c.dep a k := by
  cases act with
  | mint b =>
      simp only [view] at h
      split at h <;> simp_all
  | receive t b l =>
      simp only [view] at h
      split at h <;> simp_all
  | send t d pl w =>
      simp only [view] at h
      split at h <;> simp_all
  | recv d t pl w =>
      simp only [view] at h
      split at h <;> simp_all
  | deliver t b l =>
      simp only [view] at h
      split at h
      · rename_i ht
        obtain ⟨rfl, rfl, hv⟩ : b = a ∧ l = k ∧ c.dep b l = v := by
          simpa using h
        exact ⟨by rw [ht], hv.symm⟩
      · simp_all

/-! ### The fold

One join fold serves every row: each atom contributes an optional
cut. -/

/-- Join the contributions of a selector over an atom list. -/
def foldJoin {α : Type*} (g : α → Option (Cut P)) : List α → Cut P
  | [] => czero P
  | atom :: E =>
      match g atom with
      | some v => cjoin v (foldJoin g E)
      | none => foldJoin g E

omit [DecidableEq P] in
theorem foldJoin_le {α : Type*} {g : α → Option (Cut P)} {E : List α}
    {t : Cut P} (h : ∀ atom ∈ E, ∀ v, g atom = some v → v ≤ t) :
    foldJoin g E ≤ t := by
  induction E with
  | nil => exact czero_le t
  | cons atom E ih =>
      have htail := ih fun b hb => h b (List.mem_cons_of_mem atom hb)
      show (match g atom with
        | some v => cjoin v (foldJoin g E)
        | none => foldJoin g E) ≤ t
      cases hg : g atom with
      | some v =>
          exact cjoin_le (h atom List.mem_cons_self v hg) htail
      | none => exact htail

omit [DecidableEq P] in
theorem le_foldJoin {α : Type*} {g : α → Option (Cut P)} {E : List α}
    {atom : α} {v : Cut P} (ha : atom ∈ E) (hg : g atom = some v) :
    v ≤ foldJoin g E := by
  induction E with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons b E ih =>
      show v ≤ (match g b with
        | some w => cjoin w (foldJoin g E)
        | none => foldJoin g E)
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [hg]
        exact le_cjoin_left v (foldJoin g E)
      · cases hgb : g b with
        | some w => exact le_trans (ih hmem) (le_cjoin_right w _)
        | none => exact ih hmem

/-- The plane-tagged report channel: the join of the peer's received
thresholds on one plane. -/
def reportRow (pl : Plane) (E : List (Atom P)) (q : P) : Cut P :=
  foldJoin (fun atom =>
    match atom with
    | .report s pl' v => if s = q ∧ pl' = pl then some v else none
    | _ => none) E

/-- The witness channel: the join of the testimony vectors on the
peer's received events. Testimony speaks the receipt plane. -/
def witnessRow (E : List (Atom P)) (q : P) : Cut P :=
  foldJoin (fun atom =>
    match atom with
    | .received a _ v => if a = q then some v else none
    | _ => none) E

/-- The recorded fold: per peer the join of delivery-plane report
thresholds and witnessed testimony. The observation-boundary note records
this as a receipt-plane lower-bound avenue, with its channels naming
different planes. -/
def foldRow (E : List (Atom P)) (q : P) : Cut P :=
  cjoin (reportRow .delivery E q) (witnessRow E q)

/-- The plane-blind mixed fold: every channel joined, receipt-plane
reports included. The shape of an untyped report door. -/
def mixedRow (E : List (Atom P)) (q : P) : Cut P :=
  cjoin (reportRow .receipt E q) (foldRow E q)

/-- One delivery-closure pass: join in the evidence-fixed testimony
of every visible event the row already covers. Sound for the
delivery target because delivery coverage forces the whole cited
vector through the causal gate. -/
def closeOnce (E : List (Atom P)) (rows : P → Cut P) (q : P) : Cut P :=
  cjoin (rows q)
    (foldJoin (fun atom =>
      match atom with
      | .received a k v => if 1 ≤ k ∧ k ≤ rows q a then some v else none
      | .applied a k v => if 1 ≤ k ∧ k ≤ rows q a then some v else none
      | _ => none) E)

/-- Iterated dependency closure over a base row family. -/
def closeIter (E : List (Atom P)) (base : P → Cut P) :
    ℕ → P → Cut P
  | 0 => base
  | n + 1 => closeOnce E (closeIter E base n)

/-- The observer's own receipt cut, replayed from its evidence. -/
def selfObserved (o : P) (base : Cut P) : List (Atom P) → Cut P
  | [] => base
  | .minted :: E =>
      selfObserved o (fun b => if b = o then base o + 1 else base b) E
  | .received _ _ v :: E => selfObserved o (cjoin base v) E
  | .applied _ _ _ :: E => selfObserved o base E
  | .report _ _ _ :: E => selfObserved o base E
  | .sent _ _ _ :: E => selfObserved o base E

/-- The observer's own delivery cut, replayed from its evidence.
Authoring leaves it alone (fork `F1`-no); only applied atoms move
it. -/
def selfDelivered (o : P) (base : Cut P) : List (Atom P) → Cut P
  | [] => base
  | .applied _ _ v :: E => selfDelivered o (cjoin base v) E
  | .minted :: E => selfDelivered o base E
  | .received _ _ _ :: E => selfDelivered o base E
  | .report _ _ _ :: E => selfDelivered o base E
  | .sent _ _ _ :: E => selfDelivered o base E

/-- The repaired delivery extractor: the exact self row beside the
delivery-report rows closed under retained testimony. The witness
channel contributes nothing, because testimony has no reporter-row
delivery footprint under fork `F1`-no. -/
def closedDeliveryRows (o : P) (E : List (Atom P)) (n : ℕ) :
    P → Cut P :=
  fun q =>
    if q = o then selfDelivered o (czero P) E
    else closeIter E (reportRow .delivery E) n q

/-! ### Evidence soundness

Every atom's guarantee, extracted once by one induction over the
run. This is the direct-seed half plane-indexed
footprint table: a report atom bounds its named plane at the source;
a received atom fixes its event's testimony and bounds the author's
receipt plane; an applied atom bounds the observer's delivery plane.
A received atom has no delivery-plane consequence at any station,
and the countermodels below prove none can be added. -/

theorem evidence_atom_sound {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) :
    ∀ atom ∈ evidence o c tr,
      (∀ s pl v, atom = .report s pl v →
        v ≤ planeCut (runOn c tr) pl s) ∧
      (∀ a k v, atom = .received a k v →
        1 ≤ k ∧ k ≤ (runOn c tr).minted a ∧
          (runOn c tr).dep a k = v ∧ v ≤ (runOn c tr).observed a) ∧
      (∀ a k v, atom = .applied a k v →
        1 ≤ k ∧ k ≤ (runOn c tr).minted a ∧
          (runOn c tr).dep a k = v ∧ v ≤ (runOn c tr).delivered o) := by
  induction tr generalizing c with
  | nil =>
      intro atom ha
      exact (List.not_mem_nil ha).elim
  | cons act tr ih =>
      intro atom ha
      obtain ⟨hen, hl'⟩ := hl
      have ha' : atom ∈ (view o c act).toList ++
          evidence o (apply c act) tr := ha
      rcases List.mem_append.mp ha' with hhead | htail
      · have hview : view o c act = some atom :=
          Option.mem_toList.mp hhead
        refine ⟨?_, ?_, ?_⟩
        · rintro s pl v rfl
          obtain rfl := view_report hview
          have hmail : (s, o, pl, v) ∈ c.mail := hen
          exact le_trans (fun x => h.mail_true (s, o, pl, v) hmail x)
            (le_trans (planeCut_le_apply c (.recv o s pl v) pl s)
              (planeCut_le_runOn (apply c (.recv o s pl v)) tr pl s))
        · rintro a k v rfl
          obtain ⟨rfl, rfl⟩ := view_received hview
          obtain ⟨hk1, hkm⟩ := hen
          have hkeep : (apply c (.receive o a k)).dep a k = c.dep a k :=
            dep_apply_eq c _ hkm
          have hkm' : k ≤ (apply c (.receive o a k)).minted a :=
            le_trans hkm (minted_le_apply c _ a)
          have hdep : (runOn (apply c (.receive o a k)) tr).dep a k
              = c.dep a k := by
            rw [dep_runOn_eq _ tr hkm', hkeep]
          have hauthor : c.dep a k ≤ c.observed a := by
            refine h.observed_closed a a k hk1 ?_
            rw [h.observed_self_exact a]
            exact hkm
          exact ⟨hk1, le_trans hkm' (minted_le_runOn _ tr a), hdep,
            le_trans hauthor
              (le_trans (observed_le_apply c (.receive o a k) a)
                (observed_le_runOn (apply c (.receive o a k)) tr a))⟩
        · rintro a k v rfl
          obtain ⟨rfl, rfl⟩ := view_applied hview
          obtain ⟨hheld, hcont, hcov⟩ := hen
          obtain ⟨hk1, hkm⟩ := h.held_minted o a k hheld
          have hkeep : (apply c (.deliver o a k)).dep a k = c.dep a k :=
            dep_apply_eq c _ hkm
          have hkm' : k ≤ (apply c (.deliver o a k)).minted a :=
            le_trans hkm (minted_le_apply c _ a)
          have hdep : (runOn (apply c (.deliver o a k)) tr).dep a k
              = c.dep a k := by
            rw [dep_runOn_eq _ tr hkm', hkeep]
          have hjoin : c.dep a k
              ≤ (apply c (.deliver o a k)).delivered o := by
            show c.dep a k
              ≤ if o = o then cjoin (c.delivered o) (c.dep a k)
                else c.delivered o
            rw [if_pos rfl]
            exact le_cjoin_right _ _
          exact ⟨hk1, le_trans hkm' (minted_le_runOn _ tr a), hdep,
            le_trans hjoin
              (delivered_le_runOn (apply c (.deliver o a k)) tr o)⟩
      · exact ih (wf_apply h hen) hl' atom htail

/-- A plane-tagged report row is sound for its named plane. -/
theorem reportRow_le_planeCut {o : P} {c : Config P}
    {tr : List (Act P)} (h : WF c) (hl : Legal c tr) (pl : Plane)
    (q : P) :
    reportRow pl (evidence o c tr) q ≤ planeCut (runOn c tr) pl q := by
  refine foldJoin_le ?_
  intro atom ha v hg
  cases atom with
  | report s pl' w =>
      have hg' : (if s = q ∧ pl' = pl then some w else none)
          = some v := hg
      by_cases hcase : s = q ∧ pl' = pl
      · rw [if_pos hcase] at hg'
        obtain rfl := Option.some.inj hg'
        exact hcase.2 ▸ hcase.1 ▸
          (evidence_atom_sound h hl _ ha).1 s pl' w rfl
      · rw [if_neg hcase] at hg'
        exact nomatch hg'
  | minted => exact nomatch hg
  | received a k w => exact nomatch hg
  | applied a k w => exact nomatch hg
  | sent d pl' w => exact nomatch hg

/-- The plane-blind mixed fold is sound for the receipt target:
delivery-plane reports transfer through the plane order, and a
peer's event testimony records that peer's receipt checkpoint. No
plane identification is used. -/
theorem mixedRow_le_observed {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) (q : P) :
    mixedRow (evidence o c tr) q ≤ (runOn c tr).observed q := by
  refine cjoin_le (reportRow_le_planeCut h hl .receipt q)
    (cjoin_le ?_ (foldJoin_le ?_))
  · exact le_trans (reportRow_le_planeCut h hl .delivery q)
      ((wf_runOn h hl).delivered_le_observed q)
  · intro atom ha v hg
    cases atom with
    | received a k w =>
        have hg' : (if a = q then some w else none) = some v := hg
        by_cases hai : a = q
        · rw [if_pos hai] at hg'
          obtain rfl := Option.some.inj hg'
          exact hai ▸ ((evidence_atom_sound h hl _ ha).2.1 a k w
            rfl).2.2.2
        · rw [if_neg hai] at hg'
          exact nomatch hg'
    | minted => exact nomatch hg
    | applied a k w => exact nomatch hg
    | report s pl w => exact nomatch hg
    | sent d pl w => exact nomatch hg

/-- The recorded fold is a sub-join of the mixed fold, so it is
receipt-sound too. -/
theorem foldRow_le_observed {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) (q : P) :
    foldRow (evidence o c tr) q ≤ (runOn c tr).observed q :=
  le_trans (le_cjoin_right _ _) (mixedRow_le_observed h hl q)

/-- Every delivery-closure pass over a delivery-sound base stays
delivery-sound: a covered index is a delivered index, and delivery
cuts dominate the testimony of what they carry. -/
theorem closeIter_le_delivered {o : P} {c : Config P}
    {tr : List (Act P)} (h : WF c) (hl : Legal c tr)
    {base : P → Cut P}
    (hbase : ∀ q, base q ≤ (runOn c tr).delivered q) (n : ℕ) (q : P) :
    closeIter (evidence o c tr) base n q
      ≤ (runOn c tr).delivered q := by
  induction n with
  | zero => exact hbase q
  | succ n ih =>
      refine cjoin_le ih (foldJoin_le ?_)
      intro atom ha v hg
      cases atom with
      | received a k w =>
          have hg' :
              (if 1 ≤ k ∧
                  k ≤ closeIter (evidence o c tr) base n q a
                then some w else none) = some v := hg
          by_cases hcond : 1 ≤ k ∧
              k ≤ closeIter (evidence o c tr) base n q a
          · rw [if_pos hcond] at hg'
            obtain rfl := Option.some.inj hg'
            obtain ⟨-, -, hfix, -⟩ :=
              (evidence_atom_sound h hl _ ha).2.1 a k w rfl
            have hcover : k ≤ (runOn c tr).delivered q a :=
              le_trans hcond.2 (ih a)
            exact hfix ▸
              (wf_runOn h hl).delivered_closed q a k hcond.1 hcover
          · rw [if_neg hcond] at hg'
            exact nomatch hg'
      | applied a k w =>
          have hg' :
              (if 1 ≤ k ∧
                  k ≤ closeIter (evidence o c tr) base n q a
                then some w else none) = some v := hg
          by_cases hcond : 1 ≤ k ∧
              k ≤ closeIter (evidence o c tr) base n q a
          · rw [if_pos hcond] at hg'
            obtain rfl := Option.some.inj hg'
            obtain ⟨-, -, hfix, -⟩ :=
              (evidence_atom_sound h hl _ ha).2.2 a k w rfl
            have hcover : k ≤ (runOn c tr).delivered q a :=
              le_trans hcond.2 (ih a)
            exact hfix ▸
              (wf_runOn h hl).delivered_closed q a k hcond.1 hcover
          · rw [if_neg hcond] at hg'
            exact nomatch hg'
      | minted => exact nomatch hg
      | report s pl w => exact nomatch hg
      | sent d pl w => exact nomatch hg

theorem selfObserved_append (o : P) (base : Cut P)
    (l₁ l₂ : List (Atom P)) :
    selfObserved o base (l₁ ++ l₂)
      = selfObserved o (selfObserved o base l₁) l₂ := by
  induction l₁ generalizing base with
  | nil => rfl
  | cons atom l₁ ih => cases atom <;> exact ih _

omit [DecidableEq P] in
theorem selfDelivered_append (o : P) (base : Cut P)
    (l₁ l₂ : List (Atom P)) :
    selfDelivered o base (l₁ ++ l₂)
      = selfDelivered o (selfDelivered o base l₁) l₂ := by
  induction l₁ generalizing base with
  | nil => rfl
  | cons atom l₁ ih => cases atom <;> exact ih _

/-- The observer's receipt cut is evidence-determined: replaying the
local history from the starting cut lands exactly on the final cut. -/
theorem selfObserved_evidence (o : P) (c : Config P)
    (tr : List (Act P)) :
    selfObserved o (c.observed o) (evidence o c tr)
      = (runOn c tr).observed o := by
  induction tr generalizing c with
  | nil => rfl
  | cons act tr ih =>
      have hstep :
          selfObserved o (c.observed o) ((view o c act).toList)
            = (apply c act).observed o := by
        cases act with
        | mint a =>
            show selfObserved o (c.observed o)
                (if a = o then some Atom.minted else none).toList
              = if o = a then mintKnow c a else c.observed o
            by_cases ha : a = o
            · rw [if_pos ha, if_pos ha.symm, ha]
              show (fun b => if b = o then c.observed o o + 1
                else c.observed o b) = mintKnow c o
              rfl
            · rw [if_neg ha, if_neg (fun hoa => ha hoa.symm)]
              rfl
        | receive s a k =>
            show selfObserved o (c.observed o)
                (if s = o then some (.received a k (c.dep a k))
                  else none).toList
              = if o = s then cjoin (c.observed s) (c.dep a k)
                  else c.observed o
            by_cases hs : s = o
            · rw [if_pos hs, if_pos hs.symm, hs]
              rfl
            · rw [if_neg hs, if_neg (fun hos => hs hos.symm)]
              rfl
        | deliver s a k =>
            show selfObserved o (c.observed o)
                (if s = o then some (.applied a k (c.dep a k))
                  else none).toList
              = c.observed o
            by_cases hs : s = o
            · rw [if_pos hs]
              rfl
            · rw [if_neg hs]
              rfl
        | send s d pl v =>
            show selfObserved o (c.observed o)
                (if s = o then some (.sent d pl v) else none).toList
              = c.observed o
            by_cases hs : s = o
            · rw [if_pos hs]
              rfl
            · rw [if_neg hs]
              rfl
        | recv d s pl v =>
            show selfObserved o (c.observed o)
                (if d = o then some (.report s pl v) else none).toList
              = c.observed o
            by_cases hd : d = o
            · rw [if_pos hd]
              rfl
            · rw [if_neg hd]
              rfl
      have hev : evidence o c (act :: tr)
          = (view o c act).toList ++ evidence o (apply c act) tr := rfl
      rw [runOn, hev, selfObserved_append, hstep]
      exact ih (apply c act)

/-- The observer's delivery cut is evidence-determined too: the
`F3`-explicit boundary. -/
theorem selfDelivered_evidence (o : P) (c : Config P)
    (tr : List (Act P)) :
    selfDelivered o (c.delivered o) (evidence o c tr)
      = (runOn c tr).delivered o := by
  induction tr generalizing c with
  | nil => rfl
  | cons act tr ih =>
      have hstep :
          selfDelivered o (c.delivered o) ((view o c act).toList)
            = (apply c act).delivered o := by
        cases act with
        | mint a =>
            show selfDelivered o (c.delivered o)
                (if a = o then some Atom.minted else none).toList
              = c.delivered o
            by_cases ha : a = o
            · rw [if_pos ha]
              rfl
            · rw [if_neg ha]
              rfl
        | receive s a k =>
            show selfDelivered o (c.delivered o)
                (if s = o then some (.received a k (c.dep a k))
                  else none).toList
              = c.delivered o
            by_cases hs : s = o
            · rw [if_pos hs]
              rfl
            · rw [if_neg hs]
              rfl
        | deliver s a k =>
            show selfDelivered o (c.delivered o)
                (if s = o then some (.applied a k (c.dep a k))
                  else none).toList
              = if o = s then cjoin (c.delivered s) (c.dep a k)
                  else c.delivered o
            by_cases hs : s = o
            · rw [if_pos hs, if_pos hs.symm, hs]
              rfl
            · rw [if_neg hs, if_neg (fun hos => hs hos.symm)]
              rfl
        | send s d pl v =>
            show selfDelivered o (c.delivered o)
                (if s = o then some (.sent d pl v) else none).toList
              = c.delivered o
            by_cases hs : s = o
            · rw [if_pos hs]
              rfl
            · rw [if_neg hs]
              rfl
        | recv d s pl v =>
            show selfDelivered o (c.delivered o)
                (if d = o then some (.report s pl v) else none).toList
              = c.delivered o
            by_cases hd : d = o
            · rw [if_pos hd]
              rfl
            · rw [if_neg hd]
              rfl
      have hev : evidence o c (act :: tr)
          = (view o c act).toList ++ evidence o (apply c act) tr := rfl
      rw [runOn, hev, selfDelivered_append, hstep]
      exact ih (apply c act)

end Evidence

/-! ## The plane-indexed fibers

The S809 abstract layer instantiated twice at the split machine: one
fiber per target plane over the same runs. Realizability is
target-indexed; a row can be correct for the receipt target and
false even as a lower bound for the delivery target. -/

section PlaneFibers

variable {P : Type*} [DecidableEq P]

/-- The legal runs from the initial state carrying evidence `E`. -/
def Fib (o : P) (E : List (Atom P)) : Set (List (Act P)) :=
  {tr | Legal (init P) tr ∧ evidence o (init P) tr = E}

theorem mem_Fib {o : P} {E : List (Atom P)} {tr : List (Act P)} :
    tr ∈ Fib o E ↔
      Legal (init P) tr ∧ evidence o (init P) tr = E :=
  Iff.rfl

/-- The evidence fiber of one reachable class, read at one target
plane, under a chosen extractor. -/
def planeFiber (pl : Plane) (o : P) (E : List (Atom P))
    (rows : P → Cut P) (hne : (Fib o E).Nonempty) :
    EvidenceFiber P (List (Act P)) :=
  { runs := Fib o E
    nonempty := hne
    final := fun tr q => planeCut (runOn (init P) tr) pl q
    row := rows }

/-- The plane-blind mixed fold is a sound receipt-plane extractor. -/
theorem sound_receipt_mixedRow (o : P) (E : List (Atom P))
    (hne : (Fib o E).Nonempty) :
    Sound (planeFiber .receipt o E (mixedRow E) hne) := by
  intro tr htr q
  have := mixedRow_le_observed (o := o) (wf_init (P := P)) htr.1 q
  rwa [htr.2] at this

/-- The recorded fold is a sound receipt-plane extractor. -/
theorem sound_receipt_foldRow (o : P) (E : List (Atom P))
    (hne : (Fib o E).Nonempty) :
    Sound (planeFiber .receipt o E (foldRow E) hne) := by
  intro tr htr q
  have := foldRow_le_observed (o := o) (wf_init (P := P)) htr.1 q
  rwa [htr.2] at this

/-- The repaired delivery extractor is a sound delivery-plane
extractor: report rows closed under retained testimony, the exact
self row beside them, and no witness-channel contribution. -/
theorem sound_delivery_closedRows (o : P) (E : List (Atom P))
    (hne : (Fib o E).Nonempty) (n : ℕ) :
    Sound (planeFiber .delivery o E (closedDeliveryRows o E n) hne) := by
  intro tr htr q
  show closedDeliveryRows o E n q
    ≤ planeCut (runOn (init P) tr) .delivery q
  show (if q = o then selfDelivered o (czero P) E
    else closeIter E (reportRow .delivery E) n q)
    ≤ (runOn (init P) tr).delivered q
  by_cases hq : q = o
  · rw [if_pos hq, hq, ← htr.2]
    exact le_of_eq (selfDelivered_evidence o (init P) tr)
  · rw [if_neg hq]
    have hbase : ∀ p, reportRow .delivery (evidence o (init P) tr) p
        ≤ (runOn (init P) tr).delivered p := fun p =>
      reportRow_le_planeCut (wf_init (P := P)) htr.1 .delivery p
    have hle := closeIter_le_delivered (o := o) (wf_init (P := P))
      htr.1 hbase n q
    rwa [htr.2] at hle

end PlaneFibers

/-! ## The plane countermodel

Three stations: the observer, an author, and a reporter kept silent
here. The author's opener reaches the observer; the observer authors
its own opener citing it and takes the loopback receipt so both fold
rows carry a testimony atom. Read against the receipt plane the fold
rows are sound. Read against the delivery plane the roster meet of
the recorded fold claims the author's opener applied at every roster
peer, and the run at hand falsifies the claim at every roster peer:
nothing was ever delivered. The failure is an overclaim in the
current run, not a missing witness in another. -/

section PlaneCountermodel

/-- The countermodel roster. -/
abbrev Station := Fin 3

/-- The observer. -/
def obs : Station := 0

/-- The author whose opener the fold misreads. -/
def author : Station := 1

/-- The reporting peer of the synergy carrier; silent here. -/
def reporter : Station := 2

/-- The one-event cut of a station's opener. -/
def one (a : Station) : Cut Station := fun b => if b = a then 1 else 0

/-- The observer opener's testimony: its own coordinate and the
author opener it received first. -/
def pairVec : Cut Station := fun b =>
  if b = obs ∨ b = author then 1 else 0

/-- The run behind the plane evidence class: two mints, two object
receipts, no delivery anywhere. -/
def planeRun : List (Act Station) :=
  [.mint author, .receive obs author 1, .mint obs,
   .receive obs obs 1]

/-- The plane evidence: both openers' testimony, nothing else. -/
def planeE : List (Atom Station) :=
  [.received author 1 (one author), .minted,
   .received obs 1 pairVec]

theorem planeRun_carries_planeE : planeRun ∈ Fib obs planeE :=
  ⟨by decide, by decide⟩

theorem planeE_nonempty : (Fib obs planeE).Nonempty :=
  ⟨planeRun, planeRun_carries_planeE⟩

/-- The recorded fold is not a sound delivery-plane extractor: the
author's fold row claims its own opener applied, and the run behind
the evidence has delivered nothing. -/
theorem foldRow_not_delivery_sound :
    ¬ Sound
      (planeFiber .delivery obs planeE (foldRow planeE)
        planeE_nonempty) := by
  intro hs
  exact absurd (hs planeRun planeRun_carries_planeE author author)
    (by decide)

/-- The roster peers of the aggregate claim. -/
def planePeers : Finset Station := {obs, author}

theorem planePeers_nonempty : planePeers.Nonempty := ⟨obs, by decide⟩

/-- The polarity split on one carrier: the author-opener cut lies
inside the recorded fold's roster meet, every roster peer's receipt
cut covers it, and no roster peer's delivery cut does in the run at
hand. The meet's delivery reading is false now, not merely
unwitnessed. -/
theorem fold_meet_overclaims_delivery :
    one author ≤
        frontier
          (planeFiber .delivery obs planeE (foldRow planeE)
            planeE_nonempty)
          planePeers planePeers_nonempty ∧
      (∀ q ∈ planePeers,
        one author ≤ (runOn (init Station) planeRun).observed q) ∧
      ∀ q ∈ planePeers,
        ¬ one author ≤ (runOn (init Station) planeRun).delivered q :=
  ⟨by decide, by decide, by decide⟩

end PlaneCountermodel

/-! ## The synergy countermodel

The same roster, now with the reporter speaking. The observer
authors an opener; the author cites it; the reporter delivers both
and reports the author's opener alone on the delivery plane. The
report atom and the testimony-fixing atom interact: the raw report
row omits the observer coordinate that every same-evidence run
forces through the causal gate, so context-free footprints are not
additive and the unclosed row fails delivery-plane ECR. One closure
pass repairs the rows, and the witness run attains the repaired
rows exactly: a delivery-plane simultaneous minimum replay for this
class. The same forcing shows the plane-blind mixed fold incomplete
for its own sound receipt target, because a delivery-plane report
seeds the receipt plane through the plane order. -/

section SynergyCountermodel

/-- The witness run behind the synergy evidence class. -/
def synergyRun : List (Act Station) :=
  [.mint obs, .receive author obs 1, .mint author,
   .receive obs author 1,
   .receive reporter obs 1, .deliver reporter obs 1,
   .receive reporter author 1, .deliver reporter author 1,
   .send reporter obs .delivery (one author),
   .recv obs reporter .delivery (one author)]

/-- The synergy evidence: the observer's own mint, the author
opener's fixed testimony, and the reporter's delivery-plane report
covering it. -/
def synergyE : List (Atom Station) :=
  [.minted, .received author 1 pairVec,
   .report reporter Plane.delivery (one author)]

theorem synergyRun_carries_synergyE : synergyRun ∈ Fib obs synergyE :=
  ⟨by decide, by decide⟩

theorem synergyE_nonempty : (Fib obs synergyE).Nonempty :=
  ⟨synergyRun, synergyRun_carries_synergyE⟩

/-- Every same-evidence run forces the reporter's delivery cut past
the observer's opener: the report covers the author's opener, whose
evidence-fixed testimony cites it, and the causal gate admits no
other route. -/
theorem reporter_forced_past_observer :
    ∀ tr ∈ Fib obs synergyE,
      1 ≤ (runOn (init Station) tr).delivered reporter obs := by
  intro tr htr
  have hbase : ∀ p,
      reportRow .delivery (evidence obs (init Station) tr) p
        ≤ (runOn (init Station) tr).delivered p := fun p =>
    reportRow_le_planeCut (wf_init (P := Station)) htr.1 .delivery p
  have hsound := closeIter_le_delivered (o := obs)
    (wf_init (P := Station)) htr.1 hbase 1 reporter obs
  rw [htr.2] at hsound
  exact le_trans (by decide) hsound

/-- The raw delivery-report row is not evidence-complete: it omits
the observer coordinate that every same-evidence run forces at the
reporter. Dependency closure is owed on the delivery plane exactly
as on the single plane. -/
theorem reportRow_not_delivery_complete :
    ¬ ECR
      (planeFiber .delivery obs synergyE
        (reportRow .delivery synergyE) synergyE_nonempty)
      reporter := by
  intro hecr
  obtain ⟨tr, htr, hmiss⟩ := hecr (one obs) (by decide)
  refine hmiss fun x => ?_
  by_cases hx : x = obs
  · subst hx
    show one obs obs
      ≤ (runOn (init Station) tr).delivered reporter obs
    simpa [one] using reporter_forced_past_observer tr htr
  · show one obs x ≤ (runOn (init Station) tr).delivered reporter x
    simp [one, hx]

/-- One closure pass beside the exact self row is attained exactly
by the witness run: a delivery-plane simultaneous minimum replay for
this class. -/
theorem closedDeliveryRows_min_replay :
    MinReplay
      (planeFiber .delivery obs synergyE
        (closedDeliveryRows obs synergyE 1) synergyE_nonempty) :=
  ⟨synergyRun, synergyRun_carries_synergyE, by decide⟩

/-- The repaired delivery extractor is evidence-complete at every
peer on this class. -/
theorem closedDeliveryRows_delivery_complete (q : Station) :
    ECR
      (planeFiber .delivery obs synergyE
        (closedDeliveryRows obs synergyE 1) synergyE_nonempty) q :=
  minReplay_ecr _ closedDeliveryRows_min_replay q

/-- Plane coupling: the plane-blind mixed fold is incomplete even
for its sound receipt target, because the delivery-plane report
forces receipt-plane facts through the plane order, and the raw
join closes under neither. -/
theorem mixedRow_not_receipt_complete :
    ¬ ECR
      (planeFiber .receipt obs synergyE (mixedRow synergyE)
        synergyE_nonempty)
      reporter := by
  intro hecr
  obtain ⟨tr, htr, hmiss⟩ := hecr (one obs) (by decide)
  refine hmiss fun x => ?_
  by_cases hx : x = obs
  · subst hx
    have hforced := reporter_forced_past_observer tr htr
    have horder :=
      (wf_runOn (wf_init (P := Station)) htr.1).delivered_le_observed
        reporter obs
    show one obs obs
      ≤ (runOn (init Station) tr).observed reporter obs
    simpa [one] using le_trans hforced horder
  · show one obs x ≤ (runOn (init Station) tr).observed reporter x
    simp [one, hx]

end SynergyCountermodel

end TwoPlaneRealizability
end MinervaOrder

/-! ## Axiom footprint

The two-plane layer admits no domain axioms beyond the mathlib
baseline. These guards make any footprint growth fail the build. -/

/-- info: 'MinervaOrder.TwoPlaneRealizability.observed_le_mintKnow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.observed_le_mintKnow

/-- info: 'MinervaOrder.TwoPlaneRealizability.observed_le_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.observed_le_apply

/-- info: 'MinervaOrder.TwoPlaneRealizability.observed_le_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.observed_le_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.delivered_le_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.delivered_le_apply

/-- info: 'MinervaOrder.TwoPlaneRealizability.delivered_le_runOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.delivered_le_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.planeCut_le_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.planeCut_le_apply

/-- info: 'MinervaOrder.TwoPlaneRealizability.planeCut_le_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.planeCut_le_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.minted_le_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.minted_le_apply

/-- info: 'MinervaOrder.TwoPlaneRealizability.minted_le_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.minted_le_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.dep_apply_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.dep_apply_eq

/-- info: 'MinervaOrder.TwoPlaneRealizability.dep_runOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.dep_runOn_eq

/-- info: 'MinervaOrder.TwoPlaneRealizability.wf_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.wf_init

/-- info: 'MinervaOrder.TwoPlaneRealizability.wf_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.wf_apply

/-- info: 'MinervaOrder.TwoPlaneRealizability.wf_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.wf_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.dep_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.dep_mono

/-- info: 'MinervaOrder.TwoPlaneRealizability.observed_le_author' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.observed_le_author

/-- info: 'MinervaOrder.TwoPlaneRealizability.deliver_unit_increment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.deliver_unit_increment

/-- info: 'MinervaOrder.TwoPlaneRealizability.view_report' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.view_report

/-- info: 'MinervaOrder.TwoPlaneRealizability.view_received' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.view_received

/-- info: 'MinervaOrder.TwoPlaneRealizability.view_applied' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.view_applied

/-- info: 'MinervaOrder.TwoPlaneRealizability.foldJoin_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.foldJoin_le

/-- info: 'MinervaOrder.TwoPlaneRealizability.le_foldJoin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.le_foldJoin

/-- info: 'MinervaOrder.TwoPlaneRealizability.evidence_atom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.evidence_atom_sound

/-- info: 'MinervaOrder.TwoPlaneRealizability.reportRow_le_planeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.reportRow_le_planeCut

/-- info: 'MinervaOrder.TwoPlaneRealizability.mixedRow_le_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.mixedRow_le_observed

/-- info: 'MinervaOrder.TwoPlaneRealizability.foldRow_le_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.foldRow_le_observed

/-- info: 'MinervaOrder.TwoPlaneRealizability.closeIter_le_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.closeIter_le_delivered

/-- info: 'MinervaOrder.TwoPlaneRealizability.selfObserved_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.selfObserved_append

/-- info: 'MinervaOrder.TwoPlaneRealizability.selfDelivered_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.selfDelivered_append

/-- info: 'MinervaOrder.TwoPlaneRealizability.selfObserved_evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.selfObserved_evidence

/-- info: 'MinervaOrder.TwoPlaneRealizability.selfDelivered_evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.selfDelivered_evidence

/-- info: 'MinervaOrder.TwoPlaneRealizability.mem_Fib' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.mem_Fib

/-- info: 'MinervaOrder.TwoPlaneRealizability.sound_receipt_mixedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.sound_receipt_mixedRow

/-- info: 'MinervaOrder.TwoPlaneRealizability.sound_receipt_foldRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.sound_receipt_foldRow

/-- info: 'MinervaOrder.TwoPlaneRealizability.sound_delivery_closedRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.sound_delivery_closedRows

/-- info: 'MinervaOrder.TwoPlaneRealizability.planeRun_carries_planeE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.planeRun_carries_planeE

/-- info: 'MinervaOrder.TwoPlaneRealizability.planeE_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.planeE_nonempty

/-- info: 'MinervaOrder.TwoPlaneRealizability.foldRow_not_delivery_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.foldRow_not_delivery_sound

/-- info: 'MinervaOrder.TwoPlaneRealizability.planePeers_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.planePeers_nonempty

/-- info: 'MinervaOrder.TwoPlaneRealizability.fold_meet_overclaims_delivery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.fold_meet_overclaims_delivery

/-- info: 'MinervaOrder.TwoPlaneRealizability.synergyRun_carries_synergyE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.synergyRun_carries_synergyE

/-- info: 'MinervaOrder.TwoPlaneRealizability.synergyE_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.synergyE_nonempty

/-- info: 'MinervaOrder.TwoPlaneRealizability.reporter_forced_past_observer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.reporter_forced_past_observer

/-- info: 'MinervaOrder.TwoPlaneRealizability.reportRow_not_delivery_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.reportRow_not_delivery_complete

/-- info: 'MinervaOrder.TwoPlaneRealizability.closedDeliveryRows_min_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.closedDeliveryRows_min_replay

/-- info: 'MinervaOrder.TwoPlaneRealizability.closedDeliveryRows_delivery_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.closedDeliveryRows_delivery_complete

/-- info: 'MinervaOrder.TwoPlaneRealizability.mixedRow_not_receipt_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.mixedRow_not_receipt_complete

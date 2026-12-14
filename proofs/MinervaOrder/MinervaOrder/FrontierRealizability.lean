/-
Frontier realizability over the testimony machine (S809 intake).

Layer-1 statements for the R-132 residue: when is the combined
testimony fold complete for knowledge, not merely algebraically
greatest? The abstract layer characterizes Evidence-Class and
Frontier-Class Realizability as evidence-fiber meet equalities: ECR at
a peer is exactly "the forced cut equals the explicit row", FCR is the
same equality after the roster meet, ECR implies FCR, and meet
reflection is the exact condition under which the two grades coincide.
A simultaneous minimum replay is strictly stronger than peerwise ECR,
with a kernel-checked separation.

The operational layer is a finite trace model normalized
testimony machine, in which receipt and application delivery are one
plane: minting folds the author's whole delivered cut into the event's
testimony with the own coordinate incremented, delivery is the causal
gate (contiguity plus dependency coverage), reports are truthful
lower-bound claims on a duplication-absorbing mail plane, and the
observer's evidence is its local history under perfect recall. Runs
are finite action lists, so reachability is by construction and no
poset machinery is needed. The reachability invariant proves both
folds sound and the observer's own cut evidence-determined.

The countermodels carry the load. The raw combined fold (per peer the
join of report and witnessed vectors, then the roster meet, the fold
pinned in `minerva/src/metis/tests/history/emission.rs`) is NOT
evidence-complete: a report threshold that covers an event whose
evidence-fixed testimony carries a foreign coordinate forces that
coordinate at the reporter in every admissible run, while the raw row
omits it. One dependency-closure pass repairs the class here, and the
repaired rows are attained exactly by one same-evidence run. With a
silent peer the roster meet masks the defect, so FCR holds while ECR
fails and the raw extractor is not meet reflecting. A separate carrier
pins that a report does not force its sender's hidden deliveries, the
fact the report's refutation of causal-past truncation rests on;
the truncation construction itself is not modeled here.

Non-claims. No completeness theorem is stated for the closed fold
beyond the exhibited evidence classes: the general minimum-replay
theorem is the owed next slice. No
fairness content appears; finite prefixes are the only carrier. These
declarations prove no property of the shipped Rust mechanisms and
claim no refinement of them. In particular the shipped stack is
two-plane: `Producer::observe` accumulates observed-knowledge at
receipt, the `Ideal` releases application delivery later, and a
shipped event vector testifies the receipt plane (see
`docs/metis-production-recording-decision.adoc`). This model's single
plane matches the prompt; the plane declaration for the shipped
fold is a recorded charter obligation, not a theorem here. The Rust
suites pin the shipped doors, and this file is the authority on
quantifier scope at arbitrary size.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Defs.Basic

namespace MinervaOrder
namespace FrontierRealizability

/-! ## Cuts

A cut is a per-station index vector under the pointwise order. The
operational layer spells join and bottom executably so that every
countermodel computation stays kernel-decidable. -/

/-- A per-station index vector. Order, join, and meet are pointwise. -/
abbrev Cut (P : Type*) := P → ℕ

/-- The pointwise join, spelled executably. -/
def cjoin {P : Type*} (u v : Cut P) : Cut P := fun x => max (u x) (v x)

/-- The empty cut. -/
def czero (P : Type*) : Cut P := fun _ => 0

theorem le_cjoin_left {P : Type*} (u v : Cut P) : u ≤ cjoin u v :=
  fun x => le_max_left (u x) (v x)

theorem le_cjoin_right {P : Type*} (u v : Cut P) : v ≤ cjoin u v :=
  fun x => le_max_right (u x) (v x)

theorem cjoin_le {P : Type*} {u v t : Cut P} (hu : u ≤ t) (hv : v ≤ t) :
    cjoin u v ≤ t :=
  fun x => max_le (hu x) (hv x)

theorem czero_le {P : Type*} (u : Cut P) : czero P ≤ u :=
  fun x => Nat.zero_le (u x)

instance decidableCutLE {P : Type*} [Fintype P] :
    ∀ u v : Cut P, Decidable (u ≤ v) := fun _ _ =>
  decidable_of_iff _ Pi.le_def.symm

/-! ## Evidence fibers

The abstract layer. An evidence fiber packages one observer evidence
class: the nonempty set of admissible runs carrying that evidence,
each run's final per-peer delivered cuts, and the explicit per-peer
lower-bound rows an extractor computed from the evidence. Knowledge is
universal quantification over the fiber, so the greatest cut known
witnessed by a peer is the pointwise minimum of that peer's final cuts
across the fiber. -/

section Fibers

variable {P R : Type*}

/-- One observer evidence class: the same-evidence admissible runs,
their final per-peer cuts, and the explicit extracted rows. -/
structure EvidenceFiber (P R : Type*) where
  /-- The admissible runs carrying this exact observer evidence. -/
  runs : Set R
  /-- The class is reachable: some admissible run carries it. -/
  nonempty : runs.Nonempty
  /-- Each run's final delivered cut, per peer. -/
  final : R → P → Cut P
  /-- The extractor's explicit lower-bound row, per peer. -/
  row : P → Cut P

variable (F : EvidenceFiber P R)

/-- The forced cut of a peer: the pointwise minimum of its final cuts
across the fiber. The greatest cut the observer knows the peer
witnessed. -/
noncomputable def forced (q : P) : Cut P :=
  fun x => sInf {n | ∃ r ∈ F.runs, F.final r q x = n}

/-- The extractor is sound: every row bounds the peer's final cut in
every same-evidence run. The lattice-algebra layer. -/
def Sound : Prop := ∀ r ∈ F.runs, ∀ q, F.row q ≤ F.final r q

/-- Evidence-Class Realizability at a peer: every cut outside the
explicit row has a same-evidence run in which that peer misses it. -/
def ECR (q : P) : Prop :=
  ∀ c : Cut P, ¬ c ≤ F.row q → ∃ r ∈ F.runs, ¬ c ≤ F.final r q

/-- One run attains every row simultaneously. Strictly stronger than
peerwise ECR. -/
def MinReplay : Prop := ∃ r ∈ F.runs, ∀ q, F.final r q = F.row q

theorem forced_le_final {r : R} (hr : r ∈ F.runs) (q : P) :
    forced F q ≤ F.final r q :=
  fun _ => Nat.sInf_le ⟨r, hr, rfl⟩

/-- The forced cut is attained coordinatewise: below it lies no slack. -/
theorem exists_final_eq_forced (q x : P) :
    ∃ r ∈ F.runs, F.final r q x = forced F q x := by
  have hne : {n | ∃ r ∈ F.runs, F.final r q x = n}.Nonempty := by
    obtain ⟨r, hr⟩ := F.nonempty
    exact ⟨F.final r q x, r, hr, rfl⟩
  exact Nat.sInf_mem hne

theorem row_le_forced (hs : Sound F) (q : P) : F.row q ≤ forced F q := by
  intro x
  obtain ⟨r, hr, hval⟩ := exists_final_eq_forced F q x
  exact hval ▸ hs r hr q x

/-- Peer-indexed knowledge reading: the observer knows the peer
witnessed `c` exactly when `c` lies below the forced cut. -/
theorem knows_peer_iff_le_forced (q : P) (c : Cut P) :
    (∀ r ∈ F.runs, c ≤ F.final r q) ↔ c ≤ forced F q := by
  constructor
  · intro h x
    obtain ⟨r, hr, hval⟩ := exists_final_eq_forced F q x
    exact hval ▸ h r hr x
  · intro h r hr
    exact le_trans h (forced_le_final F hr q)

/-- ECR at a peer is exactly the evidence-fiber equality: the forced
cut equals the explicit row. The equational form a mechanization
checks instead of the two-quantifier realizability statement. -/
theorem ecr_iff_forced_eq_row (hs : Sound F) (q : P) :
    ECR F q ↔ forced F q = F.row q := by
  constructor
  · intro hecr
    refine le_antisymm ?_ (row_le_forced F hs q)
    by_contra hlt
    obtain ⟨r, hr, hmiss⟩ := hecr (forced F q) hlt
    exact hmiss (forced_le_final F hr q)
  · intro heq c hc
    by_contra hall
    refine hc (heq ▸ (knows_peer_iff_le_forced F q c).mp fun r hr => ?_)
    exact not_not.mp fun hn => hall ⟨r, hr, hn⟩

/-- ECR names the row exactly: under ECR the explicit row is the
greatest cut known witnessed by the named peer. -/
theorem row_exact_of_ecr (hs : Sound F) (q : P) (hecr : ECR F q)
    (c : Cut P) : (∀ r ∈ F.runs, c ≤ F.final r q) ↔ c ≤ F.row q := by
  rw [knows_peer_iff_le_forced, (ecr_iff_forced_eq_row F hs q).mp hecr]

/-- A simultaneous minimum replay settles ECR for every peer at once. -/
theorem minReplay_ecr (hmin : MinReplay F) (q : P) : ECR F q := by
  obtain ⟨r, hr, hall⟩ := hmin
  exact fun c hc => ⟨r, hr, fun hle => hc (hall q ▸ hle)⟩

end Fibers

/-! ## The aggregate frontier

The roster meet erases attribution, so the aggregate claims are
stated separately, over a nonempty finite peer set. -/

section Frontier

variable {P R : Type*} (F : EvidenceFiber P R) (Q : Finset P)
  (hQ : Q.Nonempty)

/-- The aggregate frontier: the roster meet of the explicit rows. -/
def frontier : Cut P := fun x => Q.inf' hQ fun q => F.row q x

/-- The forced common cut: the roster meet of the forced cuts. -/
noncomputable def commonForced : Cut P :=
  fun x => Q.inf' hQ fun q => forced F q x

/-- Frontier-Class Realizability: every cut outside the frontier has a
same-evidence run in which some roster peer misses it. -/
def FCR : Prop :=
  ∀ c : Cut P, ¬ c ≤ frontier F Q hQ →
    ∃ r ∈ F.runs, ∃ q ∈ Q, ¬ c ≤ F.final r q

/-- Meet reflection: aggregate equality forces every peerwise
equality. The exact condition under which FCR and ECR coincide. -/
def MeetReflecting : Prop :=
  commonForced F Q hQ = frontier F Q hQ → ∀ q ∈ Q, forced F q = F.row q

theorem frontier_le_commonForced (hs : Sound F) :
    frontier F Q hQ ≤ commonForced F Q hQ :=
  fun x => Finset.le_inf' hQ _ fun q hq =>
    le_trans (Finset.inf'_le _ hq) (row_le_forced F hs q x)

/-- Aggregate knowledge reading: the observer knows every roster peer
witnessed `c` exactly when `c` lies below the forced common cut. -/
theorem knows_common_iff_le_commonForced (c : Cut P) :
    (∀ r ∈ F.runs, ∀ q ∈ Q, c ≤ F.final r q) ↔
      c ≤ commonForced F Q hQ := by
  constructor
  · intro h x
    exact Finset.le_inf' hQ _ fun q hq =>
      (knows_peer_iff_le_forced F q c).mp (fun r hr => h r hr q hq) x
  · intro h r hr q hq
    refine (knows_peer_iff_le_forced F q c).mpr (fun x => ?_) r hr
    exact le_trans (h x) (Finset.inf'_le _ hq)

/-- FCR is exactly the aggregate evidence-fiber equality: the forced
common cut equals the frontier. -/
theorem fcr_iff_commonForced_eq_frontier (hs : Sound F) :
    FCR F Q hQ ↔ commonForced F Q hQ = frontier F Q hQ := by
  constructor
  · intro hfcr
    refine le_antisymm ?_ (frontier_le_commonForced F Q hQ hs)
    by_contra hlt
    obtain ⟨r, hr, q, hq, hmiss⟩ := hfcr (commonForced F Q hQ) hlt
    exact hmiss
      ((knows_common_iff_le_commonForced F Q hQ _).mpr le_rfl r hr q hq)
  · intro heq c hc
    by_contra hall
    refine hc
      (heq ▸ (knows_common_iff_le_commonForced F Q hQ c).mp
        fun r hr q hq => ?_)
    exact not_not.mp fun hn => hall ⟨r, hr, q, hq, hn⟩

/-- FCR names the frontier exactly: under FCR the aggregate frontier
is the greatest cut known witnessed by every roster peer. The barred
R-132 wording has exactly this truth condition. -/
theorem frontier_exact_of_fcr (hs : Sound F) (hfcr : FCR F Q hQ)
    (c : Cut P) :
    (∀ r ∈ F.runs, ∀ q ∈ Q, c ≤ F.final r q) ↔ c ≤ frontier F Q hQ := by
  rw [knows_common_iff_le_commonForced F Q hQ,
    (fcr_iff_commonForced_eq_frontier F Q hQ hs).mp hfcr]

/-- Peerwise realizability settles the aggregate: ECR at every roster
peer implies FCR. The converse fails; see the masking countermodel. -/
theorem ecr_implies_fcr (hecr : ∀ q ∈ Q, ECR F q) : FCR F Q hQ := by
  intro c hc
  obtain ⟨x, hx⟩ := not_forall.mp fun hall => hc fun x => hall x
  obtain ⟨q, hq, hrow⟩ := (Finset.inf'_lt_iff hQ).mp (lt_of_not_ge hx)
  obtain ⟨r, hr, hmiss⟩ :=
    hecr q hq c fun hle => absurd (hle x) (not_le.mpr hrow)
  exact ⟨r, hr, q, hq, hmiss⟩

/-- Under meet reflection the two realizability grades coincide. -/
theorem fcr_iff_ecr_of_meetReflecting (hs : Sound F)
    (hmr : MeetReflecting F Q hQ) :
    FCR F Q hQ ↔ ∀ q ∈ Q, ECR F q := by
  constructor
  · intro hfcr q hq
    exact (ecr_iff_forced_eq_row F hs q).mpr
      (hmr ((fcr_iff_commonForced_eq_frontier F Q hQ hs).mp hfcr) q hq)
  · exact ecr_implies_fcr F Q hQ

end Frontier

/-! ## The testimony machine

The operational layer, normalized single-plane
conventions. Minting folds the author's whole delivered cut into the
new event's testimony with the own coordinate incremented, so
authorship is self-delivery and event vectors are exact checkpoints.
Delivery is the causal gate: contiguity at the author coordinate,
coverage at every other. Reports are truthful lower-bound claims on a
mail plane that absorbs duplication and reordering; receipt consumes
nothing. -/

section Machine

variable {P : Type*} [DecidableEq P]

/-- One machine action. -/
inductive Act (P : Type*) where
  /-- Station `a` authors its next event. -/
  | mint (a : P) : Act P
  /-- Station `s` delivers event `(a, k)`. -/
  | deliver (s a : P) (k : ℕ) : Act P
  /-- Station `s` emits the report "my delivered cut dominates `v`"
  toward `d`. -/
  | send (s d : P) (v : Cut P) : Act P
  /-- Station `d` receives a report from `s`. Mail is not consumed. -/
  | recv (d s : P) (v : Cut P) : Act P

/-- The global machine state. -/
structure Config (P : Type*) where
  /-- Events authored so far, per author. Indices are gap-free from 1. -/
  minted : P → ℕ
  /-- The testimony vector of event `(a, k)`. Junk above `minted a`. -/
  dep : P → ℕ → Cut P
  /-- Each station's delivered cut, self-inclusive. -/
  delivered : P → Cut P
  /-- Reports in flight: source, destination, threshold. -/
  mail : List (P × P × Cut P)

/-- The initial state: nothing authored, delivered, or sent. -/
def init (P : Type*) : Config P :=
  { minted := fun _ => 0
    dep := fun _ _ => czero P
    delivered := fun _ => czero P
    mail := [] }

/-- The cut a mint stamps as the new event's testimony: the author's
delivered cut with its own coordinate incremented. -/
def mintKnow (c : Config P) (a : P) : Cut P :=
  fun b => if b = a then c.delivered a a + 1 else c.delivered a b

theorem delivered_le_mintKnow (c : Config P) (a : P) :
    c.delivered a ≤ mintKnow c a := by
  intro x
  unfold mintKnow
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx]

/-- The enabling preconditions of the normalized machine: minting is
free, delivery has the causal gate's shape, a report claims at most
the sender's delivered cut, receipt requires a matching sent report. -/
def Enabled (c : Config P) : Act P → Prop
  | .mint _ => True
  | .deliver s a k =>
      k = c.delivered s a + 1 ∧ k ≤ c.minted a ∧
        ∀ b, b ≠ a → c.dep a k b ≤ c.delivered s b
  | .send s _ v => ∀ b, v b ≤ c.delivered s b
  | .recv d s v => (s, d, v) ∈ c.mail

/-- The transition function. Minting stamps the incremented cut as the
event's testimony; delivery joins the event's testimony into the
recipient's cut. -/
def apply (c : Config P) : Act P → Config P
  | .mint a =>
      { minted := fun b => if b = a then c.minted a + 1 else c.minted b
        dep := fun b k =>
          if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k
        delivered := fun b => if b = a then mintKnow c a else c.delivered b
        mail := c.mail }
  | .deliver s a k =>
      { c with
        delivered := fun b =>
          if b = s then cjoin (c.delivered s) (c.dep a k)
          else c.delivered b }
  | .send s d v => { c with mail := (s, d, v) :: c.mail }
  | .recv _ _ _ => c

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
  | .deliver _ _ _ => by unfold Enabled; exact inferInstance
  | .send _ _ _ => by unfold Enabled; exact inferInstance
  | .recv _ _ _ => by unfold Enabled; exact inferInstance

instance decidableLegal [Fintype P] :
    ∀ (c : Config P) (tr : List (Act P)), Decidable (Legal c tr)
  | _, [] => .isTrue trivial
  | c, act :: tr =>
      have : Decidable (Legal (apply c act) tr) :=
        decidableLegal (apply c act) tr
      by unfold Legal; exact inferInstance

/-! ### Growth facts

Delivered cuts and authored counts grow along every action list, and
an event's testimony is frozen once minted. These need no legality. -/

theorem delivered_le_apply (c : Config P) (act : Act P) (s : P) :
    c.delivered s ≤ (apply c act).delivered s := by
  intro x
  cases act with
  | mint a =>
      show c.delivered s x ≤ (if s = a then mintKnow c a else c.delivered s) x
      by_cases hs : s = a
      · subst hs
        simpa using delivered_le_mintKnow c s x
      · simp [hs]
  | deliver t a k =>
      show c.delivered s x ≤
        (if s = t then cjoin (c.delivered t) (c.dep a k)
          else c.delivered s) x
      by_cases hs : s = t
      · subst hs
        simpa using le_cjoin_left (c.delivered s) (c.dep a k) x
      · simp [hs]
  | send _ _ _ => exact le_rfl
  | recv _ _ _ => exact le_rfl

theorem delivered_le_runOn (c : Config P) (tr : List (Act P)) (s : P) :
    c.delivered s ≤ (runOn c tr).delivered s := by
  induction tr generalizing c with
  | nil => exact le_rfl
  | cons act tr ih =>
      exact le_trans (delivered_le_apply c act s) (ih (apply c act))

theorem minted_le_apply (c : Config P) (act : Act P) (a : P) :
    c.minted a ≤ (apply c act).minted a := by
  cases act with
  | mint b =>
      show c.minted a ≤ if a = b then c.minted b + 1 else c.minted a
      by_cases ha : a = b
      · subst ha; simp
      · simp [ha]
  | deliver _ _ _ => exact le_rfl
  | send _ _ _ => exact le_rfl
  | recv _ _ _ => exact le_rfl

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
  | deliver _ _ _ => rfl
  | send _ _ _ => rfl
  | recv _ _ _ => rfl

theorem dep_runOn_eq (c : Config P) (tr : List (Act P)) {a : P} {k : ℕ}
    (hk : k ≤ c.minted a) : (runOn c tr).dep a k = c.dep a k := by
  induction tr generalizing c with
  | nil => rfl
  | cons act tr ih =>
      rw [runOn, ih (apply c act) (le_trans hk (minted_le_apply c act a)),
        dep_apply_eq c act hk]

/-! ### The reachability invariant

Six clauses carried by every legal run from a well-formed state.
The two closure clauses are the operational content of causal
delivery, and they are what the soundness theorems spend. -/

/-- The reachability invariant. -/
structure WF (c : Config P) : Prop where
  /-- Authorship is self-delivery: the own coordinate counts exactly
  the authored events. -/
  self_exact : ∀ a, c.delivered a a = c.minted a
  /-- No delivered cut runs past an authored count. -/
  no_future : ∀ s a, c.delivered s a ≤ c.minted a
  /-- Testimony references only authored events. -/
  dep_bounded : ∀ a k, 1 ≤ k → k ≤ c.minted a →
    ∀ b, c.dep a k b ≤ c.minted b
  /-- Testimony vectors are dependency-closed cuts. -/
  dep_closed : ∀ a k, 1 ≤ k → k ≤ c.minted a →
    ∀ b j, 1 ≤ j → j ≤ c.dep a k b → c.dep b j ≤ c.dep a k
  /-- A delivered cut dominates the testimony of every event it
  carries. -/
  delivered_closed : ∀ s a k, 1 ≤ k → k ≤ c.delivered s a →
    c.dep a k ≤ c.delivered s
  /-- Every report in flight is truthful at its source. -/
  mail_true : ∀ m ∈ c.mail, ∀ x, (m.2.2 : Cut P) x ≤ c.delivered m.1 x

omit [DecidableEq P] in
theorem wf_init : WF (init P) := by
  refine ⟨fun _ => rfl, fun _ _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · intro a k hk1 hk _
    exact absurd (le_trans hk1 hk) (by simp [init])
  · intro a k hk1 hk _ _ _ _
    exact absurd (le_trans hk1 hk) (by simp [init])
  · intro s a k hk1 hk
    exact absurd (le_trans hk1 hk) (by simp [init, czero])
  · intro m hm
    exact absurd hm (by simp [init])

private theorem wf_mint {c : Config P} (h : WF c) (a : P) :
    WF (apply c (.mint a)) := by
  have know_self : mintKnow c a a = c.minted a + 1 := by
    simp [mintKnow, h.self_exact a]
  have know_other : ∀ b, b ≠ a → mintKnow c a b = c.delivered a b := by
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
      have hjd : j ≤ c.delivered a a := by
        rw [h.self_exact a]
        exact hjm
      exact le_trans (h.delivered_closed a a j hj hjd)
        (delivered_le_mintKnow c a)
    · rw [know_other b hb] at hjb
      exact le_trans (h.delivered_closed a b j hj hjb)
        (delivered_le_mintKnow c a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    show (if b = a then mintKnow c a else c.delivered b) b
      = if b = a then c.minted a + 1 else c.minted b
    by_cases hb : b = a
    · rw [if_pos hb, if_pos hb, hb, know_self]
    · rw [if_neg hb, if_neg hb]
      exact h.self_exact b
  · intro s b
    show (if s = a then mintKnow c a else c.delivered s) b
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
        k ≤ (if s = a then mintKnow c a else c.delivered s) b := hks
    show (if b = a ∧ k = c.minted a + 1 then mintKnow c a else c.dep b k)
      ≤ if s = a then mintKnow c a else c.delivered s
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
      exact h.delivered_closed s b k hk hks'
  · intro m hm x
    show (m.2.2 : Cut P) x
      ≤ (if m.1 = a then mintKnow c a else c.delivered m.1) x
    by_cases hs : m.1 = a
    · rw [if_pos hs]
      refine le_trans (h.mail_true m hm x) ?_
      rw [hs]
      exact delivered_le_mintKnow c a x
    · rw [if_neg hs]
      exact h.mail_true m hm x

private theorem wf_deliver {c : Config P} (h : WF c) {s a : P} {k : ℕ}
    (hen : Enabled c (.deliver s a k)) :
    WF (apply c (.deliver s a k)) := by
  obtain ⟨hcont, hmint, _⟩ := hen
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, h.dep_bounded, h.dep_closed, ?_, ?_⟩
  · intro b
    show (if b = s then cjoin (c.delivered s) (c.dep a k)
      else c.delivered b) b = c.minted b
    by_cases hb : b = s
    · rw [if_pos hb, hb]
      show max (c.delivered s s) (c.dep a k s) = c.minted s
      by_cases has : a = s
      · exfalso
        have hself := h.self_exact s
        rw [has] at hcont hmint
        omega
      · have hle : c.dep a k s ≤ c.minted s :=
          h.dep_bounded a k hk1 hmint s
        rw [h.self_exact s]
        exact Nat.max_eq_left hle
    · rw [if_neg hb]
      exact h.self_exact b
  · intro t b
    show (if t = s then cjoin (c.delivered s) (c.dep a k)
      else c.delivered t) b ≤ c.minted b
    by_cases ht : t = s
    · rw [if_pos ht]
      show max (c.delivered s b) (c.dep a k b) ≤ c.minted b
      exact max_le (h.no_future s b) (h.dep_bounded a k hk1 hmint b)
    · rw [if_neg ht]
      exact h.no_future t b
  · intro t b j hj hjt
    have hjt' :
        j ≤ (if t = s then cjoin (c.delivered s) (c.dep a k)
          else c.delivered t) b := hjt
    show c.dep b j ≤
      if t = s then cjoin (c.delivered s) (c.dep a k) else c.delivered t
    by_cases ht : t = s
    · rw [if_pos ht] at hjt' ⊢
      have hjt'' : j ≤ max (c.delivered s b) (c.dep a k b) := hjt'
      -- The index was already delivered, or it rides the new testimony.
      rcases le_max_iff.mp hjt'' with hold | hnew
      · exact le_trans (h.delivered_closed s b j hj hold)
          (le_cjoin_left _ _)
      · exact le_trans (h.dep_closed a k hk1 hmint b j hj hnew)
          (le_cjoin_right _ _)
    · rw [if_neg ht] at hjt' ⊢
      exact h.delivered_closed t b j hj hjt'
  · intro m hm x
    exact le_trans (h.mail_true m hm x)
      (delivered_le_apply c (.deliver s a k) m.1 x)

private theorem wf_send {c : Config P} (h : WF c) {s d : P} {v : Cut P}
    (hen : Enabled c (.send s d v)) : WF (apply c (.send s d v)) := by
  refine ⟨h.self_exact, h.no_future, h.dep_bounded, h.dep_closed,
    h.delivered_closed, ?_⟩
  intro m hm x
  rcases List.mem_cons.mp hm with rfl | hold
  · exact hen x
  · exact h.mail_true m hold x

theorem wf_apply {c : Config P} (h : WF c) {act : Act P}
    (hen : Enabled c act) : WF (apply c act) := by
  cases act with
  | mint a => exact wf_mint h a
  | deliver s a k => exact wf_deliver h hen
  | send s d v => exact wf_send h hen
  | recv d s v => exact h

theorem wf_runOn {c : Config P} (h : WF c) {tr : List (Act P)}
    (hl : Legal c tr) : WF (runOn c tr) := by
  induction tr generalizing c with
  | nil => exact h
  | cons act tr ih => exact ih (wf_apply h hl.1) hl.2

end Machine

/-! ## Observer evidence

The observer's evidence is its ordered local history: its own mints,
its deliveries with their testimony labels, its report emissions, and
its report receipts. Perfect recall means equality of the whole list. -/

section Evidence

variable {P : Type*} [DecidableEq P]

/-- One observer-local history entry. -/
inductive Atom (P : Type*) where
  /-- The observer authored an event. -/
  | minted : Atom P
  /-- The observer delivered event `(author, index)` and read its
  testimony vector. -/
  | delivered (author : P) (index : ℕ) (vector : Cut P) : Atom P
  /-- The observer received a report from `source`. -/
  | received (source : P) (threshold : Cut P) : Atom P
  /-- The observer emitted a report toward `target`. -/
  | sent (target : P) (threshold : Cut P) : Atom P

instance decidableEqAtom [Fintype P] : DecidableEq (Atom P) := fun x y =>
  match x, y with
  | .minted, .minted => .isTrue rfl
  | .delivered a k v, .delivered b l w =>
      decidable_of_iff (a = b ∧ k = l ∧ v = w) (by simp)
  | .received s v, .received t w =>
      decidable_of_iff (s = t ∧ v = w) (by simp)
  | .sent d v, .sent e w =>
      decidable_of_iff (d = e ∧ v = w) (by simp)
  | .minted, .delivered _ _ _ => .isFalse nofun
  | .minted, .received _ _ => .isFalse nofun
  | .minted, .sent _ _ => .isFalse nofun
  | .delivered _ _ _, .minted => .isFalse nofun
  | .delivered _ _ _, .received _ _ => .isFalse nofun
  | .delivered _ _ _, .sent _ _ => .isFalse nofun
  | .received _ _, .minted => .isFalse nofun
  | .received _ _, .delivered _ _ _ => .isFalse nofun
  | .received _ _, .sent _ _ => .isFalse nofun
  | .sent _ _, .minted => .isFalse nofun
  | .sent _ _, .delivered _ _ _ => .isFalse nofun
  | .sent _ _, .received _ _ => .isFalse nofun

/-- The observer-visible face of one action. -/
def view (o : P) (c : Config P) : Act P → Option (Atom P)
  | .mint a => if a = o then some .minted else none
  | .deliver s a k => if s = o then some (.delivered a k (c.dep a k)) else none
  | .send s d v => if s = o then some (.sent d v) else none
  | .recv d s v => if d = o then some (.received s v) else none

/-- The observer's evidence along a run: its local history under
perfect recall. -/
def evidence (o : P) (c : Config P) : List (Act P) → List (Atom P)
  | [] => []
  | act :: tr => (view o c act).toList ++ evidence o (apply c act) tr

/-- Only an observer receipt emits a received atom. -/
theorem view_received {o : P} {c : Config P} {act : Act P} {s : P}
    {v : Cut P} (h : view o c act = some (.received s v)) :
    act = .recv o s v := by
  cases act with
  | mint a =>
      simp only [view] at h
      split at h <;> simp_all
  | deliver t a k =>
      simp only [view] at h
      split at h <;> simp_all
  | send t d w =>
      simp only [view] at h
      split at h <;> simp_all
  | recv d t w =>
      simp only [view] at h
      split at h
      · rename_i hd
        obtain ⟨rfl, rfl⟩ : t = s ∧ w = v := by simpa using h
        rw [hd]
      · simp_all

/-- Only an observer delivery emits a delivered atom, and the atom's
vector is the event's testimony at that point. -/
theorem view_delivered {o : P} {c : Config P} {act : Act P} {a : P}
    {k : ℕ} {v : Cut P}
    (h : view o c act = some (.delivered a k v)) :
    act = .deliver o a k ∧ v = c.dep a k := by
  cases act with
  | mint b =>
      simp only [view] at h
      split at h <;> simp_all
  | send t d w =>
      simp only [view] at h
      split at h <;> simp_all
  | recv d t w =>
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

/-- Join the contributions of a selector over an evidence list. -/
def foldJoin (g : Atom P → Option (Cut P)) : List (Atom P) → Cut P
  | [] => czero P
  | atom :: E =>
      match g atom with
      | some v => cjoin v (foldJoin g E)
      | none => foldJoin g E

omit [DecidableEq P] in
theorem foldJoin_le {g : Atom P → Option (Cut P)} {E : List (Atom P)}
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
theorem le_foldJoin {g : Atom P → Option (Cut P)} {E : List (Atom P)}
    {atom : Atom P} {v : Cut P} (ha : atom ∈ E) (hg : g atom = some v) :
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

/-- The report channel: the join of the peer's received thresholds. -/
def reportRow (E : List (Atom P)) (q : P) : Cut P :=
  foldJoin (fun atom =>
    match atom with
    | .received s v => if s = q then some v else none
    | _ => none) E

/-- The witness channel: the join of the testimony vectors on the
peer's delivered events. -/
def witnessRow (E : List (Atom P)) (q : P) : Cut P :=
  foldJoin (fun atom =>
    match atom with
    | .delivered a _ v => if a = q then some v else none
    | _ => none) E

/-- The raw combined fold: per peer the join of both channels. The
fold the observation-boundary note records as the finest
replication-only frontier avenue. -/
def rawRow (E : List (Atom P)) (q : P) : Cut P :=
  cjoin (reportRow E q) (witnessRow E q)

/-- One dependency-closure pass: join in the evidence-fixed testimony
of every visible event the row already covers. -/
def closeOnce (E : List (Atom P)) (rows : P → Cut P) (q : P) : Cut P :=
  cjoin (rows q)
    (foldJoin (fun atom =>
      match atom with
      | .delivered a k v =>
          if 1 ≤ k ∧ k ≤ rows q a then some v else none
      | _ => none) E)

/-- Iterated dependency closure over the raw fold. -/
def closeIter (E : List (Atom P)) : ℕ → P → Cut P
  | 0 => rawRow E
  | n + 1 => closeOnce E (closeIter E n)

/-- The observer's own cut, replayed from its evidence. -/
def selfCut (o : P) (base : Cut P) : List (Atom P) → Cut P
  | [] => base
  | .minted :: E =>
      selfCut o (fun b => if b = o then base o + 1 else base b) E
  | .delivered _ _ v :: E => selfCut o (cjoin base v) E
  | .received _ _ :: E => selfCut o base E
  | .sent _ _ :: E => selfCut o base E

/-- The exact self row beside the closed peer rows. -/
def closedRows (o : P) (E : List (Atom P)) (n : ℕ) : P → Cut P :=
  fun q => if q = o then selfCut o (czero P) E else closeIter E n q

/-! ### Evidence soundness

Every atom's guarantee, extracted once by one induction over the run:
a received threshold bounds its sender's final cut, and a delivered
atom fixes its event's testimony, which bounds both the author's
final cut and, through delivered closure, every final cut that covers
the index. -/

theorem evidence_atom_sound {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) :
    ∀ atom ∈ evidence o c tr,
      (∀ s v, atom = .received s v →
        v ≤ (runOn c tr).delivered s) ∧
      (∀ a k v, atom = .delivered a k v →
        1 ≤ k ∧ k ≤ (runOn c tr).minted a ∧
          (runOn c tr).dep a k = v ∧ v ≤ (runOn c tr).delivered a) := by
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
        constructor
        · rintro s v rfl
          obtain rfl := view_received hview
          have hmail : (s, o, v) ∈ c.mail := hen
          exact le_trans (fun x => h.mail_true (s, o, v) hmail x)
            (le_trans (delivered_le_apply c (.recv o s v) s)
              (delivered_le_runOn (apply c (.recv o s v)) tr s))
        · rintro a k v rfl
          obtain ⟨rfl, rfl⟩ := view_delivered hview
          obtain ⟨hcont, hmint, _⟩ := hen
          have hk1 : 1 ≤ k := by omega
          have hkeep : (apply c (.deliver o a k)).dep a k = c.dep a k :=
            dep_apply_eq c _ hmint
          have hmint' : k ≤ (apply c (.deliver o a k)).minted a :=
            le_trans hmint (minted_le_apply c _ a)
          have hdep : (runOn (apply c (.deliver o a k)) tr).dep a k
              = c.dep a k := by
            rw [dep_runOn_eq _ tr hmint', hkeep]
          have hself : c.dep a k ≤ c.delivered a := by
            refine h.delivered_closed a a k hk1 ?_
            rw [h.self_exact a]
            exact hmint
          exact ⟨hk1, le_trans hmint' (minted_le_runOn _ tr a), hdep,
            le_trans hself
              (le_trans (delivered_le_apply c (.deliver o a k) a)
                (delivered_le_runOn (apply c (.deliver o a k)) tr a))⟩
      · exact ih (wf_apply h hen) hl' atom htail

/-- The raw combined fold is sound: the lattice-algebra layer of the
observation-boundary note, over the machine. -/
theorem rawRow_le_delivered {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) (q : P) :
    rawRow (evidence o c tr) q ≤ (runOn c tr).delivered q := by
  refine cjoin_le (foldJoin_le ?_) (foldJoin_le ?_)
  · intro atom ha v hg
    cases atom with
    | received s w =>
        have hg' : (if s = q then some w else none) = some v := hg
        by_cases hs : s = q
        · rw [if_pos hs] at hg'
          obtain rfl := Option.some.inj hg'
          exact hs ▸ (evidence_atom_sound h hl _ ha).1 s w rfl
        · rw [if_neg hs] at hg'
          exact nomatch hg'
    | minted => exact nomatch hg
    | delivered a k w => exact nomatch hg
    | sent d w => exact nomatch hg
  · intro atom ha v hg
    cases atom with
    | delivered a k w =>
        have hg' : (if a = q then some w else none) = some v := hg
        by_cases hai : a = q
        · rw [if_pos hai] at hg'
          obtain rfl := Option.some.inj hg'
          exact hai ▸ ((evidence_atom_sound h hl _ ha).2 a k w rfl).2.2.2
        · rw [if_neg hai] at hg'
          exact nomatch hg'
    | received s w => exact nomatch hg
    | minted => exact nomatch hg
    | sent d w => exact nomatch hg

/-- Every dependency-closure pass stays sound: a covered index is a
delivered index, and delivered cuts dominate the testimony of what
they carry. The repaired fold claims nothing the evidence does not
force. -/
theorem closeIter_le_delivered {o : P} {c : Config P} {tr : List (Act P)}
    (h : WF c) (hl : Legal c tr) (n : ℕ) (q : P) :
    closeIter (evidence o c tr) n q ≤ (runOn c tr).delivered q := by
  induction n with
  | zero => exact rawRow_le_delivered h hl q
  | succ n ih =>
      refine cjoin_le ih (foldJoin_le ?_)
      intro atom ha v hg
      cases atom with
      | delivered a k w =>
          have hg' : (if 1 ≤ k ∧ k ≤ closeIter (evidence o c tr) n q a
              then some w else none) = some v := hg
          by_cases hcond : 1 ≤ k ∧ k ≤ closeIter (evidence o c tr) n q a
          · rw [if_pos hcond] at hg'
            obtain rfl := Option.some.inj hg'
            obtain ⟨-, -, hfix, -⟩ :=
              (evidence_atom_sound h hl _ ha).2 a k w rfl
            have hcover : k ≤ (runOn c tr).delivered q a :=
              le_trans hcond.2 (ih a)
            exact hfix ▸
              (wf_runOn h hl).delivered_closed q a k hcond.1 hcover
          · rw [if_neg hcond] at hg'
            exact nomatch hg'
      | received s w => exact nomatch hg
      | minted => exact nomatch hg
      | sent d w => exact nomatch hg

theorem selfCut_append (o : P) (base : Cut P) (l₁ l₂ : List (Atom P)) :
    selfCut o base (l₁ ++ l₂) = selfCut o (selfCut o base l₁) l₂ := by
  induction l₁ generalizing base with
  | nil => rfl
  | cons atom l₁ ih => cases atom <;> exact ih _

/-- The observer's cut is evidence-determined: replaying the local
history from the starting cut lands exactly on the final cut. Perfect
recall makes the observer's own row exact. -/
theorem selfCut_evidence (o : P) (c : Config P) (tr : List (Act P)) :
    selfCut o (c.delivered o) (evidence o c tr)
      = (runOn c tr).delivered o := by
  induction tr generalizing c with
  | nil => rfl
  | cons act tr ih =>
      have hstep :
          selfCut o (c.delivered o) ((view o c act).toList)
            = (apply c act).delivered o := by
        cases act with
        | mint a =>
            show selfCut o (c.delivered o)
                (if a = o then some Atom.minted else none).toList
              = if o = a then mintKnow c a else c.delivered o
            by_cases ha : a = o
            · rw [if_pos ha, if_pos ha.symm, ha]
              show (fun b => if b = o then c.delivered o o + 1
                else c.delivered o b) = mintKnow c o
              rfl
            · rw [if_neg ha, if_neg (fun hoa => ha hoa.symm)]
              rfl
        | deliver s a k =>
            show selfCut o (c.delivered o)
                (if s = o then some (.delivered a k (c.dep a k))
                  else none).toList
              = if o = s then cjoin (c.delivered s) (c.dep a k)
                  else c.delivered o
            by_cases hs : s = o
            · rw [if_pos hs, if_pos hs.symm, hs]
              rfl
            · rw [if_neg hs, if_neg (fun hos => hs hos.symm)]
              rfl
        | send s d v =>
            show selfCut o (c.delivered o)
                (if s = o then some (.sent d v) else none).toList
              = c.delivered o
            by_cases hs : s = o
            · rw [if_pos hs]
              rfl
            · rw [if_neg hs]
              rfl
        | recv d s v =>
            show selfCut o (c.delivered o)
                (if d = o then some (.received s v) else none).toList
              = c.delivered o
            by_cases hd : d = o
            · rw [if_pos hd]
              rfl
            · rw [if_neg hd]
              rfl
      have hev : evidence o c (act :: tr)
          = (view o c act).toList ++ evidence o (apply c act) tr := rfl
      rw [runOn, hev, selfCut_append, hstep]
      exact ih (apply c act)

end Evidence

/-! ## The operational fibers

The abstract layer instantiated at the machine: for one exact
evidence value, the fiber of legal runs carrying it, the final cuts,
and a chosen extractor. -/

section OperationalFibers

variable {P : Type*} [DecidableEq P]

/-- The legal runs from the initial state carrying evidence `E`. -/
def Fib (o : P) (E : List (Atom P)) : Set (List (Act P)) :=
  {tr | Legal (init P) tr ∧ evidence o (init P) tr = E}

theorem mem_Fib {o : P} {E : List (Atom P)} {tr : List (Act P)} :
    tr ∈ Fib o E ↔
      Legal (init P) tr ∧ evidence o (init P) tr = E :=
  Iff.rfl

/-- The evidence fiber of one reachable class under a chosen
extractor. -/
def operationalFiber (o : P) (E : List (Atom P)) (rows : P → Cut P)
    (hne : (Fib o E).Nonempty) : EvidenceFiber P (List (Act P)) :=
  { runs := Fib o E
    nonempty := hne
    final := fun tr q => (runOn (init P) tr).delivered q
    row := rows }

theorem sound_rawRow (o : P) (E : List (Atom P))
    (hne : (Fib o E).Nonempty) :
    Sound (operationalFiber o E (rawRow E) hne) := by
  intro tr htr q
  have := rawRow_le_delivered (o := o) (wf_init (P := P)) htr.1 q
  rwa [htr.2] at this

theorem sound_closedRows (o : P) (E : List (Atom P))
    (hne : (Fib o E).Nonempty) (n : ℕ) :
    Sound (operationalFiber o E (closedRows o E n) hne) := by
  intro tr htr q
  show (if q = o then selfCut o (czero P) E else closeIter E n q)
    ≤ (runOn (init P) tr).delivered q
  by_cases hq : q = o
  · rw [if_pos hq, hq, ← htr.2]
    exact le_of_eq (selfCut_evidence o (init P) tr)
  · rw [if_neg hq]
    have hle := closeIter_le_delivered (o := o) (wf_init (P := P))
      htr.1 n q
    rwa [htr.2] at hle

end OperationalFibers

/-! ## The closure countermodel

Five stations: the observer, a wide author whose opener's testimony
carries a foreign coordinate, the ground author of that coordinate, a
talker who reports covering the opener, and a silent peer. The
observer delivers both events and receives the talker's report. The
raw combined fold gives the talker the row `wide: 1` alone, yet every
same-evidence run forces the talker past `ground: 1`: covering the
opener means delivering it, and delivering it means delivering its
evidence-fixed dependency. So the raw fold fails ECR, the roster meet
masks the failure behind the silent peer, and FCR holds anyway. One
closure pass repairs the rows, and the witness run attains the
repaired rows exactly, so the closed extractor satisfies ECR at every
peer through one simultaneous minimum replay. -/

section ClosureCountermodel

/-- The countermodel roster. -/
abbrev Station := Fin 5

/-- The observer. -/
def obs : Station := 0

/-- The author whose opener carries a foreign coordinate. -/
def wide : Station := 1

/-- The author of the foreign coordinate. -/
def ground : Station := 2

/-- The reporting peer. -/
def talker : Station := 3

/-- The silent peer that masks the meet. -/
def silent : Station := 4

/-- The one-event cut of a station's opener. -/
def one (a : Station) : Cut Station := fun b => if b = a then 1 else 0

/-- The wide opener's testimony: its own coordinate and the ground
opener it delivered first. -/
def wideVec : Cut Station := fun b =>
  if b = wide ∨ b = ground then 1 else 0

/-- The witness run behind the evidence class. -/
def witnessRun : List (Act Station) :=
  [.mint ground, .deliver wide ground 1, .mint wide,
   .deliver obs ground 1, .deliver obs wide 1,
   .deliver talker ground 1, .deliver talker wide 1,
   .send talker obs (one wide), .recv obs talker (one wide)]

/-- The observer evidence: both deliveries with their testimony
labels, then the talker's report covering the wide opener. -/
def classE : List (Atom Station) :=
  [.delivered ground 1 (one ground), .delivered wide 1 wideVec,
   .received talker (one wide)]

theorem witnessRun_carries_classE : witnessRun ∈ Fib obs classE :=
  ⟨by decide, by decide⟩

theorem classE_nonempty : (Fib obs classE).Nonempty :=
  ⟨witnessRun, witnessRun_carries_classE⟩

/-- Every same-evidence run forces the talker past the ground opener:
the closure pass computes `ground: 1` inside the talker's repaired
row, and the repaired row is sound. -/
theorem talker_forced_past_ground :
    ∀ tr ∈ Fib obs classE,
      1 ≤ (runOn (init Station) tr).delivered talker ground := by
  intro tr htr
  have hsound :=
    closeIter_le_delivered (o := obs) (wf_init (P := Station))
      htr.1 1 talker ground
  rw [htr.2] at hsound
  exact le_trans (by decide) hsound

/-- The raw combined fold is not evidence-complete: the talker's raw
row omits the ground opener that every same-evidence run forces. The
shipped fold avenue sits in the non-closed fork report's
`N2`, so a positive FCR/ECR verdict does not cover it as recorded. -/
theorem rawRow_not_evidence_complete :
    ¬ ECR (operationalFiber obs classE (rawRow classE) classE_nonempty)
      talker := by
  intro hecr
  obtain ⟨tr, htr, hmiss⟩ := hecr (one ground) (by decide)
  refine hmiss fun x => ?_
  by_cases hx : x = ground
  · subst hx
    show one ground ground
      ≤ (runOn (init Station) tr).delivered talker ground
    simpa [one] using talker_forced_past_ground tr htr
  · simp [one, hx]

/-- One closure pass beside the exact self row is attained exactly by
the witness run: a simultaneous minimum replay for this class. -/
theorem closedRows_min_replay :
    MinReplay
      (operationalFiber obs classE (closedRows obs classE 1)
        classE_nonempty) :=
  ⟨witnessRun, witnessRun_carries_classE, by decide⟩

/-- The repaired extractor is evidence-complete at every peer on this
class. -/
theorem closedRows_evidence_complete (q : Station) :
    ECR (operationalFiber obs classE (closedRows obs classE 1)
      classE_nonempty) q :=
  minReplay_ecr _ closedRows_min_replay q

/-- The roster peers of the aggregate claims. -/
def peers : Finset Station := {wide, ground, talker, silent}

theorem peers_nonempty : peers.Nonempty := ⟨wide, by decide⟩

/-- The silent peer masks the closure defect at the meet: FCR holds
on the raw fold while ECR fails for the named talker. Aggregate
completeness does not certify peer-indexed completeness. -/
theorem fcr_holds_while_ecr_fails :
    FCR (operationalFiber obs classE (rawRow classE) classE_nonempty)
        peers peers_nonempty ∧
      ¬ ECR (operationalFiber obs classE (rawRow classE) classE_nonempty)
        talker := by
  refine ⟨?_, rawRow_not_evidence_complete⟩
  intro c hc
  refine ⟨witnessRun, witnessRun_carries_classE, silent, by decide,
    fun hle => hc fun x => ?_⟩
  have hsilent :
      (runOn (init Station) witnessRun).delivered silent x = 0 := by
    revert x; decide
  have hfront :
      frontier
        (operationalFiber obs classE (rawRow classE) classE_nonempty)
        peers peers_nonempty x = 0 := by
    revert x; decide
  rw [hfront]
  exact le_trans (hle x) (le_of_eq hsilent)

/-- The raw extractor is not meet reflecting on this class: the
aggregate equality holds while the talker's row undersells its forced
cut. -/
theorem rawRow_not_meetReflecting :
    ¬ MeetReflecting
      (operationalFiber obs classE (rawRow classE) classE_nonempty)
      peers peers_nonempty := by
  intro hmr
  have hsound := sound_rawRow obs classE classE_nonempty
  have hcf :=
    (fcr_iff_commonForced_eq_frontier _ peers peers_nonempty hsound).mp
      fcr_holds_while_ecr_fails.1
  have hrow := hmr hcf talker (by decide)
  obtain ⟨tr, htr, hval⟩ :=
    exists_final_eq_forced
      (operationalFiber obs classE (rawRow classE) classE_nonempty)
      talker ground
  have hforced : 1 ≤ forced
      (operationalFiber obs classE (rawRow classE) classE_nonempty)
      talker ground := by
    rw [← hval]
    exact talker_forced_past_ground tr htr
  rw [hrow] at hforced
  exact absurd hforced (by decide)

end ClosureCountermodel

/-! ## The hidden-delivery countermodel

A report does not force its sender's hidden deliveries: one evidence
class, two legal runs, different final cuts at the sender. The
report's refutation of happens-before truncation rests on this fact:
the actual causal past of an under-reporting report keeps deliveries
the evidence never forced, so the necessity construction must build a
different present instead. Neither a causal past nor a truncation
operation is modeled here; this carrier delivers the non-forcing
fact alone. -/

section HiddenDelivery

/-- The evidence: one trivial report from the talker. -/
def quietE : List (Atom Station) := [.received talker (czero Station)]

/-- The talker delivers the ground opener, then reports nothing. -/
def busyRun : List (Act Station) :=
  [.mint ground, .deliver talker ground 1,
   .send talker obs (czero Station), .recv obs talker (czero Station)]

/-- The talker reports nothing, having delivered nothing. -/
def quietRun : List (Act Station) :=
  [.send talker obs (czero Station), .recv obs talker (czero Station)]

/-- Two same-evidence runs disagree on the sender's hidden delivery,
so the evidence forces neither. -/
theorem hidden_delivery_not_forced :
    busyRun ∈ Fib obs quietE ∧ quietRun ∈ Fib obs quietE ∧
      (runOn (init Station) busyRun).delivered talker ≠
        (runOn (init Station) quietRun).delivered talker :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

end HiddenDelivery

/-! ## Minimum replay is strictly stronger

Peerwise ECR does not supply one simultaneous witness: two runs can
attain the two coordinate minima separately while no run attains both. -/

section ReplaySeparation

/-- Two runs, two peers: each run starves exactly one peer. -/
def splitFiber : EvidenceFiber (Fin 2) (Fin 2) :=
  { runs := Set.univ
    nonempty := ⟨0, trivial⟩
    final := fun r q => fun _ => if r = q then 0 else 1
    row := fun _ _ => 0 }

/-- Sound rows, ECR at both peers, no simultaneous minimum replay. -/
theorem ecr_without_minReplay :
    Sound splitFiber ∧ (∀ q, ECR splitFiber q) ∧
      ¬ MinReplay splitFiber := by
  refine ⟨fun r _ q x => Nat.zero_le _, ?_, ?_⟩
  · intro q c hc
    refine ⟨q, trivial, fun hle => hc fun x => ?_⟩
    simpa [splitFiber] using hle x
  · rintro ⟨r, -, hall⟩
    have h0 := congrFun (hall (r + 1)) 0
    fin_cases r <;> simp [splitFiber] at h0

end ReplaySeparation

end FrontierRealizability
end MinervaOrder

/-! ## Axiom footprint

The realizability layer admits no domain axioms beyond the mathlib
baseline. These guards make any footprint growth fail the build. -/

/-- info: 'MinervaOrder.FrontierRealizability.le_cjoin_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.le_cjoin_left

/-- info: 'MinervaOrder.FrontierRealizability.le_cjoin_right' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.le_cjoin_right

/-- info: 'MinervaOrder.FrontierRealizability.cjoin_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.cjoin_le

/-- info: 'MinervaOrder.FrontierRealizability.czero_le' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.czero_le

/-- info: 'MinervaOrder.FrontierRealizability.forced_le_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.forced_le_final

/-- info: 'MinervaOrder.FrontierRealizability.exists_final_eq_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.exists_final_eq_forced

/-- info: 'MinervaOrder.FrontierRealizability.row_le_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.row_le_forced

/-- info: 'MinervaOrder.FrontierRealizability.knows_peer_iff_le_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.knows_peer_iff_le_forced

/-- info: 'MinervaOrder.FrontierRealizability.ecr_iff_forced_eq_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.ecr_iff_forced_eq_row

/-- info: 'MinervaOrder.FrontierRealizability.row_exact_of_ecr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.row_exact_of_ecr

/-- info: 'MinervaOrder.FrontierRealizability.minReplay_ecr' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.minReplay_ecr

/-- info: 'MinervaOrder.FrontierRealizability.frontier_le_commonForced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.frontier_le_commonForced

/-- info: 'MinervaOrder.FrontierRealizability.knows_common_iff_le_commonForced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.knows_common_iff_le_commonForced

/-- info: 'MinervaOrder.FrontierRealizability.fcr_iff_commonForced_eq_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.fcr_iff_commonForced_eq_frontier

/-- info: 'MinervaOrder.FrontierRealizability.frontier_exact_of_fcr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.frontier_exact_of_fcr

/-- info: 'MinervaOrder.FrontierRealizability.ecr_implies_fcr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.ecr_implies_fcr

/-- info: 'MinervaOrder.FrontierRealizability.fcr_iff_ecr_of_meetReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.fcr_iff_ecr_of_meetReflecting

/-- info: 'MinervaOrder.FrontierRealizability.delivered_le_mintKnow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.delivered_le_mintKnow

/-- info: 'MinervaOrder.FrontierRealizability.delivered_le_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.delivered_le_apply

/-- info: 'MinervaOrder.FrontierRealizability.delivered_le_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.delivered_le_runOn

/-- info: 'MinervaOrder.FrontierRealizability.minted_le_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.minted_le_apply

/-- info: 'MinervaOrder.FrontierRealizability.minted_le_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.minted_le_runOn

/-- info: 'MinervaOrder.FrontierRealizability.dep_apply_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.dep_apply_eq

/-- info: 'MinervaOrder.FrontierRealizability.dep_runOn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.dep_runOn_eq

/-- info: 'MinervaOrder.FrontierRealizability.wf_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.wf_init

/-- info: 'MinervaOrder.FrontierRealizability.wf_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.wf_apply

/-- info: 'MinervaOrder.FrontierRealizability.wf_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.wf_runOn

/-- info: 'MinervaOrder.FrontierRealizability.view_received' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.view_received

/-- info: 'MinervaOrder.FrontierRealizability.view_delivered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.view_delivered

/-- info: 'MinervaOrder.FrontierRealizability.foldJoin_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.foldJoin_le

/-- info: 'MinervaOrder.FrontierRealizability.le_foldJoin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.le_foldJoin

/-- info: 'MinervaOrder.FrontierRealizability.evidence_atom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.evidence_atom_sound

/-- info: 'MinervaOrder.FrontierRealizability.rawRow_le_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.rawRow_le_delivered

/-- info: 'MinervaOrder.FrontierRealizability.closeIter_le_delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.closeIter_le_delivered

/-- info: 'MinervaOrder.FrontierRealizability.selfCut_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.selfCut_append

/-- info: 'MinervaOrder.FrontierRealizability.selfCut_evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.selfCut_evidence

/-- info: 'MinervaOrder.FrontierRealizability.mem_Fib' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.mem_Fib

/-- info: 'MinervaOrder.FrontierRealizability.sound_rawRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.sound_rawRow

/-- info: 'MinervaOrder.FrontierRealizability.sound_closedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.sound_closedRows

/-- info: 'MinervaOrder.FrontierRealizability.witnessRun_carries_classE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.witnessRun_carries_classE

/-- info: 'MinervaOrder.FrontierRealizability.classE_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.classE_nonempty

/-- info: 'MinervaOrder.FrontierRealizability.talker_forced_past_ground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.talker_forced_past_ground

/-- info: 'MinervaOrder.FrontierRealizability.rawRow_not_evidence_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.rawRow_not_evidence_complete

/-- info: 'MinervaOrder.FrontierRealizability.closedRows_min_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.closedRows_min_replay

/-- info: 'MinervaOrder.FrontierRealizability.closedRows_evidence_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.closedRows_evidence_complete

/-- info: 'MinervaOrder.FrontierRealizability.peers_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.peers_nonempty

/-- info: 'MinervaOrder.FrontierRealizability.fcr_holds_while_ecr_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.fcr_holds_while_ecr_fails

/-- info: 'MinervaOrder.FrontierRealizability.rawRow_not_meetReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.rawRow_not_meetReflecting

/-- info: 'MinervaOrder.FrontierRealizability.hidden_delivery_not_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.hidden_delivery_not_forced

/-- info: 'MinervaOrder.FrontierRealizability.ecr_without_minReplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FrontierRealizability.ecr_without_minReplay

/-
The fence bridge over the base machine.

The question. Is the schedule language of the base machine of
`TwoPlaneRealizability`, with its testimonies fixed, the basic-word
language of an antimatroid?

The answer, with a correction. When the machine checks each
observation as the visible occurrence runs, its prefixes are the early
words, and the early words are not locally persistent in general
(`spoilSk_not_locallyPersistent`). The complete runs are the complete
late words (`run_iff_late`). For a realized skeleton, the run prefixes
are the late words (`runPrefix_iff_late`), so they form an antimatroid
language, and commitment to canonical words is sound on them
(`runPrefix_connected_iff_canon_eq`).

What the module owns:

* intrinsic occurrence identities (`Occ`): a mint names the index it
  authors, an object receipt and a delivery name station and event, a
  report send and a report receipt name payload and copy; the action of
  an occurrence (`actOf`); a fixed-testimony skeleton (`Skeleton`);
* the compiled skeleton: the receipt-plane state equation
  (`Skeleton.observedOf`), the mint target (`Skeleton.target`), the
  positive guards (`Skeleton.guard`, `guard_mono`), and the fences,
  which only mints carry: a report claims a lower bound only, and the
  delivery count is a precedence (`Skeleton.fence`, `fence_mint`,
  `le_planeCut_iff`);
* the state equation along runs: every part of the configuration that
  a guard reads is a function of the executed set; a guard reads the
  mail only through membership, and the order of the mail list depends
  on the schedule (`Skeleton.Inv`, `inv_init`, `Inv.step`); the two
  counter equalities of the machine, the author count at a mint and the
  delivery count at a delivery, are precedences on initial segments
  (`succ_eq_iff_precedes`), the second through
  `deliver_unit_increment`; a mint stamps its testimony exactly when the
  author's receipt cut is the target (`mintKnow_eq_iff`);
* the bridge: at an invariant state a fresh occurrence is a fitting
  machine step exactly when the early reading enables it (`step_iff`);
  skeleton runs are the early words (`admits_iff_early`); complete runs
  are the complete late words (`run_iff_late`); realization is
  late-reachability of the full skeleton (`realized_iff_reachable`); for
  a realized skeleton, run prefixes are the late words
  (`runPrefix_iff_late`), and the late reading is locally persistent
  (`runPrefix_locallyPersistent`);
* commitment on run prefixes: two run prefixes are joined by swaps
  through run prefixes exactly when their canonical words agree; the
  canonical word is a run prefix and a legal action list
  (`runPrefix_connected_iff_canon_eq`, `canon_runPrefix`,
  `step_runPrefix`, `RunPrefix.canon`); semantics (b) on the machine
  (`admits_support_iff`);
* decidability of the compiled guards and fences and of skeleton runs
  on a finite roster;
* the exhibit on two stations, decided: a machine prefix that cannot
  complete, so the early words are not locally persistent, and
  semantics (a) refuses that prefix (`spoilSk_runs`, `spoilSk_fence`,
  `spoilSk_not_locallyPersistent`, `spoilSk_refused`,
  `spoilSk_realized`).

Prefix semantics. This module adopts semantics (a): the run fixes the
observation; a prefix is judged against every testimony of its
skeleton. A run prefix is a prefix of a complete run of its skeleton
(`RunPrefix`), and a run prefix realizes its skeleton
(`RunPrefix.realized`). Realization is a property of the testimonies,
not of a configuration: `realized_iff_reachable` states it as
late-reachability of the full skeleton. Semantics (b), in which a
prefix fixes only the observations that it shows, is stated on the
machine (`admits_support_iff`) and is not adopted.

Placement. This module extends the existing schedule-language family
and adds no new family to the flat `MinervaOrder` tree. It adds no
dependency edge to the family: `CanonicalWords` already imports
`TwoPlaneRealizability` through `FloorFamily` and `TwoPlaneBridge`. As
in the other modules of the family, the namespace follows the module
name.

Premises. Runs start at genesis. The roster is finite: occurrence
identity is decidable on a finite roster, because a report payload
holds a cut. An occurrence names each object receipt once, so a
skeleton run does not repeat an object receipt; the machine admits
repeated object receipts, and they are outside this model. The total
order on occurrences that `canon` needs is an instance argument; this
module fixes no order.

Non-claims. The early words are not claimed to form an antimatroid
language; `spoilSk_not_locallyPersistent` refutes it for one skeleton. No based
intervals above a witnessed cut. No per-observer evidence order: the
commitment class is the skeleton class, with every testimony and
payload fixed. No claim here that the late family is a poset family.
`FencePosetCriterion` gives the exact criterion: mint guards are
principal before the mint, and the late family is a poset family
exactly when report bounds are principal and each received report has
one send. These declarations prove no property of the shipped Rust
history, which has no schedule commitment.
-/
import MinervaOrder.FenceCompilation
import MinervaOrder.TwoPlaneRealizability

namespace MinervaOrder

namespace FenceBridge

open FiberConnectivity LocalPersistence FenceCompilation

/-! ## The bridge to the base machine

Occurrences carry intrinsic identities: a mint names the index it
authors; an object receipt and a delivery name their station and event;
a report send and a report receipt name their payload and a copy
index. A skeleton fixes the occurrences and every authored testimony;
report payloads are part of the identity. -/

section Bridge

open TwoPlaneRealizability
open FrontierRealizability (Cut cjoin czero)

/-- A report payload: source, destination, plane, threshold. -/
abbrev Report (P : Type*) := P × P × Plane × Cut P

/-- Occurrence identities over stations `P` and report payloads `M`. -/
inductive Occurrence (P M : Type*) where
  /-- Station `a` authors event `(a, k)`. -/
  | mint (a : P) (k : ℕ) : Occurrence P M
  /-- Station `s` receives the object of event `(a, k)`. -/
  | receive (s a : P) (k : ℕ) : Occurrence P M
  /-- Station `s` delivers event `(a, k)`. -/
  | deliver (s a : P) (k : ℕ) : Occurrence P M
  /-- Copy `n` of the report `m` is sent. -/
  | send (m : M) (n : ℕ) : Occurrence P M
  /-- Copy `n` of the report `m` is received. -/
  | recv (m : M) (n : ℕ) : Occurrence P M
  deriving DecidableEq

/-- The occurrences of the base machine. -/
abbrev Occ (P : Type*) := Occurrence P (Report P)

/-- Occurrence identity is decidable on a finite roster. -/
instance decidableEqOcc {P : Type*} [DecidableEq P] [Fintype P] : DecidableEq (Occ P) :=
  inferInstance

/-- A fixed-testimony skeleton. -/
structure Skeleton (P : Type*) where
  /-- The occurrences. -/
  occ : Finset (Occ P)
  /-- The fixed testimony of every authored event. -/
  testimony : P → ℕ → Cut P

/-- The machine action of an occurrence. -/
def actOf {P : Type*} : Occ P → Act P
  | .mint a _ => .mint a
  | .receive s a k => .receive s a k
  | .deliver s a k => .deliver s a k
  | .send m _ => .send m.1 m.2.1 m.2.2.1 m.2.2.2
  | .recv m _ => .recv m.2.1 m.1 m.2.2.1 m.2.2.2

/-- The one-coordinate cut. -/
def unitCut {P : Type*} [DecidableEq P] (a : P) (k : ℕ) : Cut P := fun b => if b = a then k else 0

namespace Skeleton

variable {P : Type*} [DecidableEq P] [Fintype P] (sk : Skeleton P)

/-- The receipt cut a mint of `(a, k)` must read: the testimony with
the own coordinate lowered to `k - 1`. -/
def target (a : P) (k : ℕ) : Cut P := fun b => if b = a then k - 1 else sk.testimony a k b

/-- The fixed contribution of an occurrence to station `s`'s receipt
cut: its own mints raise its own coordinate, its object receipts join
the received testimony, nothing else writes. -/
def contrib (s : P) : Occ P → Cut P
  | .mint a k => if a = s then unitCut a k else czero P
  | .receive t a k => if t = s then sk.testimony a k else czero P
  | _ => czero P

/-- The state equation of the receipt plane, from genesis. -/
def observedOf (S : Finset (Occ P)) (s : P) : Cut P := stateOf (czero P) (sk.contrib s) S

/-- The fences: a mint of the skeleton must precede every writer whose
contribution would exceed its target. Only mints carry upper fences. -/
def fence : Occ P → Occ P → Prop
  | .mint a k, r =>
      Occurrence.mint a k ∈ sk.occ ∧ r ≠ .mint a k ∧ Spoils (sk.target a k) (sk.contrib a) r
  | _, _ => False

/-- One coordinate of a plane lower bound, in set form. -/
def planeHas : Plane → P → P → ℕ → Finset (Occ P) → Prop
  | .receipt, s, b, n, S => ∃ r ∈ S, n ≤ sk.contrib s r b
  | .delivery, s, b, n, S => Occurrence.deliver s b n ∈ S

/-- A report claims a lower bound only. -/
def lower (m : Report P) (S : Finset (Occ P)) : Prop :=
  ∀ b, 1 ≤ m.2.2.2 b → sk.planeHas m.2.2.1 m.1 b (m.2.2.2 b) S

/-- An occurrence sends the report `m`. -/
def IsSendOf (m : Report P) : Occ P → Prop
  | .send m' _ => m' = m
  | _ => False

/-- The positive guards of the skeleton. The two counter equalities of
the machine, the author's count at a mint and the delivery count at a
delivery, appear as precedences; freshness supplies the other half. -/
def guard : Occ P → Finset (Occ P) → Prop
  | .mint a k, S => 1 ≤ k ∧ (k = 1 ∨ Occurrence.mint a (k - 1) ∈ S) ∧ sk.testimony a k a = k ∧
      Witnessed (czero P) (sk.target a k) (sk.contrib a) S
  | .receive _ a k, S => 1 ≤ k ∧ Occurrence.mint a k ∈ S
  | .deliver s a k, S => 1 ≤ k ∧ Occurrence.receive s a k ∈ S ∧
      (k = 1 ∨ Occurrence.deliver s a (k - 1) ∈ S) ∧
      ∀ b, b ≠ a → 1 ≤ sk.testimony a k b → Occurrence.deliver s b (sk.testimony a k b) ∈ S
  | .send m _, S => sk.lower m S
  | .recv m _, S => ∃ y ∈ S, IsSendOf m y

omit [Fintype P] in
/-- The positive guards are monotone in the executed set. -/
theorem guard_mono : ∀ (x : Occ P) (S T : Finset (Occ P)), S ⊆ T → sk.guard x S → sk.guard x T
  | .mint _ _, _, _, hST, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, h2.imp_right (fun h => hST h), h3, witnessed_mono hST h4⟩
  | .receive _ _ _, _, _, hST, ⟨h1, h2⟩ => ⟨h1, hST h2⟩
  | .deliver _ _ _, _, _, hST, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1, hST h2, h3.imp_right (fun h => hST h), fun b hb hb1 => hST (h4 b hb hb1)⟩
  | .send m _, _, _, hST, h => fun b hb => by
      have := h b hb
      revert this
      cases m.2.2.1 with
      | receipt => exact fun ⟨r, hr, hq⟩ => ⟨r, hST hr, hq⟩
      | delivery => exact fun h => hST h
  | .recv _ _, _, _, hST, ⟨y, hy, hs⟩ => ⟨y, hST hy, hs⟩

/-- The skeleton's base gate: membership and the positive guards. -/
def base : MonotoneGate (Occ P) where
  Enabled x S := x ∈ sk.occ ∧ sk.guard x S
  mono x S T hST h := ⟨h.1, sk.guard_mono x S T hST h.2⟩

omit [Fintype P] in
/-- No occurrence is fenced from itself. -/
theorem fence_irrefl : ∀ v, ¬sk.fence v v
  | .mint _ _, ⟨_, h, _⟩ => h rfl
  | .receive _ _ _, h => h
  | .deliver _ _ _, h => h
  | .send _ _, h => h
  | .recv _ _, h => h

/-- The fence system of the skeleton. -/
def system : FenceSystem (Occ P) where
  base := sk.base
  fence := sk.fence
  irrefl := sk.fence_irrefl

omit [Fintype P] in
/-- Fence sources lie in the skeleton. -/
theorem fence_mem : ∀ v r, sk.fence v r → v ∈ sk.occ
  | .mint _ _, _, h => h.1
  | .receive _ _ _, _, h => h.elim
  | .deliver _ _ _, _, h => h.elim
  | .send _ _, _, h => h.elim
  | .recv _ _, _, h => h.elim

omit [Fintype P] in
/-- **Only mints carry upper fences.** -/
theorem fence_mint : ∀ v r, sk.fence v r → ∃ a k, v = .mint a k
  | .mint a k, _, _ => ⟨a, k, rfl⟩
  | .receive _ _ _, _, h => h.elim
  | .deliver _ _ _, _, h => h.elim
  | .send _ _, _, h => h.elim
  | .recv _ _, _, h => h.elim

/-! ### The machine side -/

/-- A skeleton step fits at a configuration: a mint authors its
identity's index and stamps the skeleton testimony. The other
occurrences have nothing beyond the machine guard. -/
def Fits (c : Config P) : Occ P → Prop
  | .mint a k => c.minted a + 1 = k ∧ mintKnow c a = sk.testimony a k
  | _ => True

/-- Runs of the skeleton from a configuration and an executed set: each
occurrence is fresh, in the skeleton, enabled by the machine, and fits.
The observation is checked when the visible occurrence runs. -/
def AdmitsFrom : Config P → Finset (Occ P) → List (Occ P) → Prop
  | _, _, [] => True
  | c, S, x :: w => x ∉ S ∧ x ∈ sk.occ ∧ Enabled c (actOf x) ∧ sk.Fits c x ∧
      AdmitsFrom (apply c (actOf x)) (insert x S) w

/-- Runs of the skeleton from genesis. -/
def Admits (w : List (Occ P)) : Prop := sk.AdmitsFrom (init P) ∅ w

/-- An admitted word is a legal action list of the base machine. -/
theorem admitsFrom_legal :
    ∀ (c : Config P) (S : Finset (Occ P)) (w : List (Occ P)),
      sk.AdmitsFrom c S w → TwoPlaneRealizability.Legal c (w.map actOf)
  | _, _, [], _ => trivial
  | _, S, _ :: w, ⟨_, _, hen, _, hw⟩ => ⟨hen, admitsFrom_legal _ (insert _ S) w hw⟩

/-! ### The state equation along runs -/

/-- The simulation invariant. The configuration is well formed, and
every part of it that a guard reads is a function of the executed set:
the author counts, the testimonies below them, the receipt cuts, the
held objects, the delivery counts, and mail membership. The order of
the mail list depends on the schedule and is not fixed here. -/
structure Inv (c : Config P) (S : Finset (Occ P)) : Prop where
  wf : WF c
  minted : ∀ a k, Occurrence.mint a k ∈ S ↔ 1 ≤ k ∧ k ≤ c.minted a
  dep : ∀ a k, 1 ≤ k → k ≤ c.minted a → c.dep a k = sk.testimony a k
  observed : ∀ s, c.observed s = sk.observedOf S s
  held : ∀ s a k, c.held s a k = true ↔ Occurrence.receive s a k ∈ S
  delivered : ∀ s a k, Occurrence.deliver s a k ∈ S ↔ 1 ≤ k ∧ k ≤ c.delivered s a
  mail : ∀ m, m ∈ c.mail ↔ ∃ y ∈ S, IsSendOf m y

/-- The invariant holds at genesis with the empty executed set. -/
theorem inv_init : sk.Inv (init P) ∅ := by
  refine ⟨wf_init, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a k
    simp [init]
    omega
  · intro a k h1 hk
    simp [init] at hk
    omega
  · intro s
    funext b
    simp [observedOf, stateOf, init, czero]
  · intro s a k
    simp [init]
  · intro s a k
    simp [init, czero]
    omega
  · intro m
    simp [init]

/-! ### Counters and the receipt plane -/

/-- **A counter equality is a precedence on initial segments.** When the
executed indices are exactly `1, …, n` and `k` is fresh, `k` is the next
index exactly when `k = 1` or `k - 1` has run. -/
theorem succ_eq_iff_precedes {n k : ℕ} {Q : ℕ → Prop} (hQ : ∀ j, Q j ↔ 1 ≤ j ∧ j ≤ n)
    (hk : ¬Q k) : n + 1 = k ↔ 1 ≤ k ∧ (k = 1 ∨ Q (k - 1)) := by
  rw [hQ] at hk
  rw [hQ]
  omega

/-- One more occurrence joins its contribution to the state equation. -/
theorem observedOf_insert (S : Finset (Occ P)) (x : Occ P) (s : P) :
    sk.observedOf (insert x S) s = sk.contrib s x ⊔ sk.observedOf S s := by
  unfold observedOf stateOf
  rw [Finset.sup_insert, sup_left_comm]

omit [Fintype P] in
/-- One coordinate of the state equation. -/
theorem observedOf_apply (S : Finset (Occ P)) (s b : P) :
    sk.observedOf S s b = S.sup fun r => sk.contrib s r b := by
  rw [observedOf, stateOf_apply]
  simp [czero]

omit [Fintype P] in
/-- A receipt-plane lower bound has an executed witness. -/
theorem le_observedOf_iff (S : Finset (Occ P)) (s b : P) (n : ℕ) :
    n ≤ sk.observedOf S s b ↔ (1 ≤ n → ∃ r ∈ S, n ≤ sk.contrib s r b) := by
  rw [observedOf_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; exact hn)]
    exact ⟨fun h _ => h, fun h => h hn⟩

omit [Fintype P] in
/-- On a well-formed state a mint joins the unit cut of its index. -/
theorem mintKnow_eq_sup {c : Config P} (hwf : WF c) (a : P) :
    mintKnow c a = unitCut a (c.minted a + 1) ⊔ c.observed a := by
  funext b
  have hself := hwf.observed_self_exact a
  by_cases hb : b = a
  · subst hb
    simp [mintKnow, unitCut, hself]
  · simp [mintKnow, unitCut, hb]

omit [Fintype P] in
/-- **The mint's exact observation.** At its index, a mint stamps the
skeleton testimony exactly when the testimony carries the index and
the author's receipt cut is the target. -/
theorem mintKnow_eq_iff {c : Config P} (hwf : WF c) {a : P} {k : ℕ} (hk : c.minted a + 1 = k) :
    mintKnow c a = sk.testimony a k ↔ sk.testimony a k a = k ∧ c.observed a = sk.target a k := by
  have hself := hwf.observed_self_exact a
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h]
      simp [mintKnow, hself, hk]
    · funext b
      by_cases hb : b = a
      · subst hb
        simp [target, hself]
        omega
      · have := congrFun h b
        simp only [mintKnow, if_neg hb] at this
        simp only [target, if_neg hb, this]
  · rintro ⟨hτ, hθ⟩
    funext b
    by_cases hb : b = a
    · subst hb
      simp [mintKnow, hself, hk, hτ]
    · have := congrFun hθ b
      simp only [target, if_neg hb] at this
      simp only [mintKnow, if_neg hb, this]

omit [Fintype P] in
/-- A plane lower bound in set form. -/
theorem le_planeCut_iff {c : Config P} {S : Finset (Occ P)} (h : sk.Inv c S) (pl : Plane)
    (s b : P) (n : ℕ) : n ≤ planeCut c pl s b ↔ (1 ≤ n → sk.planeHas pl s b n S) := by
  cases pl with
  | receipt =>
    show n ≤ c.observed s b ↔ (1 ≤ n → ∃ r ∈ S, n ≤ sk.contrib s r b)
    rw [h.observed s]
    exact sk.le_observedOf_iff S s b n
  | delivery =>
    show n ≤ c.delivered s b ↔ (1 ≤ n → Occurrence.deliver s b n ∈ S)
    rw [h.delivered s b n]
    omega

omit [Fintype P] in
/-- **The step equivalence.** At an invariant state, a fresh occurrence
is a fitting machine step exactly when the early reading enables it. -/
theorem step_iff {c : Config P} {S : Finset (Occ P)} (h : sk.Inv c S) {x : Occ P} (hx : x ∉ S) :
    (x ∈ sk.occ ∧ Enabled c (actOf x) ∧ sk.Fits c x) ↔ sk.system.early x S := by
  cases x with
  | mint a k =>
    show (Occurrence.mint a k ∈ sk.occ ∧ True ∧ (c.minted a + 1 = k ∧ mintKnow c a = sk.testimony a k)) ↔
      (Occurrence.mint a k ∈ sk.occ ∧ (1 ≤ k ∧ (k = 1 ∨ Occurrence.mint a (k - 1) ∈ S) ∧
        sk.testimony a k a = k ∧ Witnessed (czero P) (sk.target a k) (sk.contrib a) S)) ∧
        ∀ r ∈ S, ¬(Occurrence.mint a k ∈ sk.occ ∧ r ≠ Occurrence.mint a k ∧
          Spoils (sk.target a k) (sk.contrib a) r)
    have hcount : c.minted a + 1 = k ↔ 1 ≤ k ∧ (k = 1 ∨ Occurrence.mint a (k - 1) ∈ S) :=
      succ_eq_iff_precedes (Q := fun j => Occurrence.mint a j ∈ S) (fun j => h.minted a j) hx
    have hobs : c.observed a = sk.target a k ↔
        (∀ r ∈ S, ¬Spoils (sk.target a k) (sk.contrib a) r) ∧
          Witnessed (czero P) (sk.target a k) (sk.contrib a) S := by
      rw [h.observed a, observedOf, stateOf_eq_iff_spoils]
      exact ⟨fun h => h.2, fun h => ⟨fun _ => Nat.zero_le _, h⟩⟩
    constructor
    · rintro ⟨hocc, -, hk, hknow⟩
      obtain ⟨hτ, hθ⟩ := (sk.mintKnow_eq_iff h.wf hk).mp hknow
      obtain ⟨hsp, hwit⟩ := hobs.mp hθ
      exact ⟨⟨hocc, (hcount.mp hk).1, (hcount.mp hk).2, hτ, hwit⟩, fun r hr hf => hsp r hr hf.2.2⟩
    · rintro ⟨⟨hocc, hk1, hc, hτ, hwit⟩, hf⟩
      have hk := hcount.mpr ⟨hk1, hc⟩
      refine ⟨hocc, trivial, hk, (sk.mintKnow_eq_iff h.wf hk).mpr ⟨hτ, hobs.mpr ⟨?_, hwit⟩⟩⟩
      intro r hr hs
      refine hf r hr ⟨hocc, ?_, hs⟩
      rintro rfl
      exact hx hr
  | receive s a k =>
    show (Occurrence.receive s a k ∈ sk.occ ∧ (1 ≤ k ∧ k ≤ c.minted a) ∧ True) ↔
      (Occurrence.receive s a k ∈ sk.occ ∧ (1 ≤ k ∧ Occurrence.mint a k ∈ S)) ∧ ∀ r ∈ S, ¬False
    rw [h.minted a k]
    constructor
    · rintro ⟨hocc, hk, -⟩
      exact ⟨⟨hocc, hk.1, hk⟩, fun _ _ h => h⟩
    · rintro ⟨⟨hocc, -, hk⟩, -⟩
      exact ⟨hocc, hk, trivial⟩
  | deliver s a k =>
    show (Occurrence.deliver s a k ∈ sk.occ ∧ (c.held s a k = true ∧ k = c.delivered s a + 1 ∧
        ∀ b, b ≠ a → c.dep a k b ≤ c.delivered s b) ∧ True) ↔
      (Occurrence.deliver s a k ∈ sk.occ ∧ (1 ≤ k ∧ Occurrence.receive s a k ∈ S ∧
        (k = 1 ∨ Occurrence.deliver s a (k - 1) ∈ S) ∧
        ∀ b, b ≠ a → 1 ≤ sk.testimony a k b → Occurrence.deliver s b (sk.testimony a k b) ∈ S)) ∧
        ∀ r ∈ S, ¬False
    have hcount : c.delivered s a + 1 = k ↔ 1 ≤ k ∧ (k = 1 ∨ Occurrence.deliver s a (k - 1) ∈ S) :=
      succ_eq_iff_precedes (Q := fun j => Occurrence.deliver s a j ∈ S) (fun j => h.delivered s a j) hx
    have hcross : Occurrence.receive s a k ∈ S → ((∀ b, b ≠ a → c.dep a k b ≤ c.delivered s b) ↔
        ∀ b, b ≠ a → 1 ≤ sk.testimony a k b → Occurrence.deliver s b (sk.testimony a k b) ∈ S) := by
      intro hr
      obtain ⟨hk1, hkm⟩ := h.wf.held_minted s a k ((h.held s a k).mpr hr)
      rw [h.dep a k hk1 hkm]
      refine forall_congr' fun b => imp_congr_right fun _ => ?_
      rw [h.delivered s b]
      omega
    constructor
    · rintro ⟨hocc, ⟨hheld, hk, hc⟩, -⟩
      have hr := (h.held s a k).mp hheld
      obtain ⟨hk1, hprev⟩ := hcount.mp hk.symm
      exact ⟨⟨hocc, hk1, hr, hprev, (hcross hr).mp hc⟩, fun _ _ h => h⟩
    · rintro ⟨⟨hocc, hk1, hr, hc, hcr⟩, -⟩
      exact ⟨hocc, ⟨(h.held s a k).mpr hr, (hcount.mpr ⟨hk1, hc⟩).symm, (hcross hr).mpr hcr⟩,
        trivial⟩
  | send m n =>
    show (Occurrence.send m n ∈ sk.occ ∧ (∀ b, m.2.2.2 b ≤ planeCut c m.2.2.1 m.1 b) ∧ True) ↔
      (Occurrence.send m n ∈ sk.occ ∧ sk.lower m S) ∧ ∀ r ∈ S, ¬False
    have hl : (∀ b, m.2.2.2 b ≤ planeCut c m.2.2.1 m.1 b) ↔ sk.lower m S :=
      forall_congr' fun b => sk.le_planeCut_iff h _ _ _ _
    rw [hl]
    exact ⟨fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, fun _ _ h => h⟩, fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩⟩
  | recv m n =>
    show (Occurrence.recv m n ∈ sk.occ ∧ m ∈ c.mail ∧ True) ↔
      (Occurrence.recv m n ∈ sk.occ ∧ ∃ y ∈ S, IsSendOf m y) ∧ ∀ r ∈ S, ¬False
    rw [h.mail]
    exact ⟨fun ⟨a, b, _⟩ => ⟨⟨a, b⟩, fun _ _ h => h⟩, fun ⟨⟨a, b⟩, _⟩ => ⟨a, b, trivial⟩⟩

/-- An occurrence that writes nothing leaves the receipt plane. -/
theorem observedOf_insert_of_silent {x : Occ P} (hx : ∀ s, sk.contrib s x = czero P)
    (S : Finset (Occ P)) (s : P) : sk.observedOf (insert x S) s = sk.observedOf S s := by
  rw [observedOf_insert, hx s]
  funext b
  simp [czero]

/-- An occurrence that sends nothing leaves the mail. -/
theorem sends_insert_of_silent {x : Occ P} (hx : ∀ m, ¬IsSendOf m x) (S : Finset (Occ P))
    (m : Report P) :
    (∃ y ∈ insert x S, IsSendOf m y) ↔ ∃ y ∈ S, IsSendOf m y := by
  constructor
  · rintro ⟨y, hy, hs⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact absurd hs (hx m)
    · exact ⟨y, hy, hs⟩
  · rintro ⟨y, hy, hs⟩
    exact ⟨y, Finset.mem_insert_of_mem hy, hs⟩

/-- **The invariant steps.** -/
theorem Inv.step {c : Config P} {S : Finset (Occ P)} (h : sk.Inv c S) {x : Occ P} (hx : x ∉ S)
    (hen : Enabled c (actOf x)) (hfit : sk.Fits c x) :
    sk.Inv (apply c (actOf x)) (insert x S) := by
  have hwf := wf_apply h.wf hen
  cases x with
  | mint a k =>
    obtain ⟨hk, hknow⟩ := hfit
    have e_held : (apply c (actOf (.mint a k))).held = c.held := rfl
    have e_del : (apply c (actOf (.mint a k))).delivered = c.delivered := rfl
    have e_mail : (apply c (actOf (.mint a k))).mail = c.mail := rfl
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b j
      show Occurrence.mint b j ∈ insert (Occurrence.mint a k) S ↔
        1 ≤ j ∧ j ≤ (if b = a then c.minted a + 1 else c.minted b)
      rw [Finset.mem_insert, h.minted b j]
      by_cases hb : b = a
      · subst hb
        simp only [Occurrence.mint.injEq, true_and, if_true]
        omega
      · simp [hb]
    · intro b j hj1 hj
      change j ≤ (if b = a then c.minted a + 1 else c.minted b) at hj
      show (if b = a ∧ j = c.minted a + 1 then mintKnow c a else c.dep b j) = sk.testimony b j
      by_cases hbj : b = a ∧ j = c.minted a + 1
      · rw [if_pos hbj]
        obtain ⟨hb, hj'⟩ := hbj
        rw [hb, hj', hk]
        exact hknow
      · rw [if_neg hbj]
        apply h.dep b j hj1
        by_cases hb : b = a
        · subst hb
          simp only [if_true] at hj
          simp only [true_and] at hbj
          omega
        · simpa [hb] using hj
    · intro t
      show (if t = a then mintKnow c a else c.observed t) =
        sk.observedOf (insert (Occurrence.mint a k) S) t
      rw [observedOf_insert, ← h.observed t]
      by_cases ht : t = a
      · subst ht
        rw [if_pos rfl, mintKnow_eq_sup h.wf, hk]
        simp [contrib]
      · rw [if_neg ht]
        funext b
        simp [contrib, Ne.symm ht, czero]
    · intro s b j
      rw [e_held, h.held s b j, Finset.mem_insert]
      simp only [reduceCtorEq, false_or]
    · intro s b j
      rw [e_del, Finset.mem_insert, h.delivered s b j]
      simp only [reduceCtorEq, false_or]
    · intro m
      rw [e_mail, h.mail m, sends_insert_of_silent (x := Occurrence.mint a k) (fun _ h => h) S m]
  | receive s a k =>
    obtain ⟨hk1, hkm⟩ := hen
    have e_min : (apply c (actOf (.receive s a k))).minted = c.minted := rfl
    have e_dep : (apply c (actOf (.receive s a k))).dep = c.dep := rfl
    have e_del : (apply c (actOf (.receive s a k))).delivered = c.delivered := rfl
    have e_mail : (apply c (actOf (.receive s a k))).mail = c.mail := rfl
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b j
      rw [e_min, Finset.mem_insert, h.minted b j]
      simp only [reduceCtorEq, false_or]
    · rw [e_dep, e_min]
      exact h.dep
    · intro t
      show (if t = s then cjoin (c.observed s) (c.dep a k) else c.observed t) =
        sk.observedOf (insert (Occurrence.receive s a k) S) t
      rw [observedOf_insert, ← h.observed t, h.dep a k hk1 hkm]
      by_cases ht : t = s
      · subst ht
        rw [if_pos rfl]
        funext b
        simp [contrib, cjoin, max_comm]
      · rw [if_neg ht]
        funext b
        simp [contrib, Ne.symm ht, czero]
    · intro t b j
      show (if t = s ∧ b = a ∧ j = k then true else c.held t b j) = true ↔
        Occurrence.receive t b j ∈ insert (Occurrence.receive s a k) S
      rw [Finset.mem_insert, ← h.held t b j]
      by_cases htbj : t = s ∧ b = a ∧ j = k
      · rw [if_pos htbj]
        simp [htbj]
      · rw [if_neg htbj]
        simp only [Occurrence.receive.injEq]
        tauto
    · intro t b j
      rw [e_del, Finset.mem_insert, h.delivered t b j]
      simp only [reduceCtorEq, false_or]
    · intro m
      rw [e_mail, h.mail m, sends_insert_of_silent (x := Occurrence.receive s a k) (fun _ h => h) S m]
  | deliver s a k =>
    have hinc := deliver_unit_increment h.wf hen
    obtain ⟨-, hcont, -⟩ := hen
    have e_min : (apply c (actOf (.deliver s a k))).minted = c.minted := rfl
    have e_dep : (apply c (actOf (.deliver s a k))).dep = c.dep := rfl
    have e_obs : (apply c (actOf (.deliver s a k))).observed = c.observed := rfl
    have e_held : (apply c (actOf (.deliver s a k))).held = c.held := rfl
    have e_mail : (apply c (actOf (.deliver s a k))).mail = c.mail := rfl
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b j
      rw [e_min, Finset.mem_insert, h.minted b j]
      simp only [reduceCtorEq, false_or]
    · rw [e_dep, e_min]
      exact h.dep
    · intro t
      rw [e_obs, sk.observedOf_insert_of_silent (fun _ => rfl) S t]
      exact h.observed t
    · intro t b j
      rw [e_held, h.held t b j, Finset.mem_insert]
      simp only [reduceCtorEq, false_or]
    · intro t b j
      rw [Finset.mem_insert, h.delivered t b j]
      by_cases ht : t = s
      · subst ht
        show _ ↔ 1 ≤ j ∧ j ≤ (apply c (Act.deliver t a k)).delivered t b
        rw [hinc b]
        by_cases hb : b = a
        · subst hb
          simp only [Occurrence.deliver.injEq, true_and, if_true]
          omega
        · simp [hb]
      · have : (apply c (Act.deliver s a k)).delivered t = c.delivered t := by
          show (if t = s then cjoin (c.delivered s) (c.dep a k) else c.delivered t) = _
          rw [if_neg ht]
        show _ ↔ 1 ≤ j ∧ j ≤ (apply c (Act.deliver s a k)).delivered t b
        rw [this]
        simp [ht]
    · intro m
      rw [e_mail, h.mail m, sends_insert_of_silent (x := Occurrence.deliver s a k) (fun _ h => h) S m]
  | send m n =>
    have e_min : (apply c (actOf (.send m n))).minted = c.minted := rfl
    have e_dep : (apply c (actOf (.send m n))).dep = c.dep := rfl
    have e_obs : (apply c (actOf (.send m n))).observed = c.observed := rfl
    have e_held : (apply c (actOf (.send m n))).held = c.held := rfl
    have e_del : (apply c (actOf (.send m n))).delivered = c.delivered := rfl
    refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b j
      rw [e_min, Finset.mem_insert, h.minted b j]
      simp only [reduceCtorEq, false_or]
    · rw [e_dep, e_min]
      exact h.dep
    · intro t
      rw [e_obs, sk.observedOf_insert_of_silent (fun _ => rfl) S t]
      exact h.observed t
    · intro t b j
      rw [e_held, h.held t b j, Finset.mem_insert]
      simp only [reduceCtorEq, false_or]
    · intro t b j
      rw [e_del, Finset.mem_insert, h.delivered t b j]
      simp only [reduceCtorEq, false_or]
    · intro m'
      show m' ∈ m :: c.mail ↔ ∃ y ∈ insert (Occurrence.send m n) S, IsSendOf m' y
      rw [List.mem_cons, h.mail m']
      constructor
      · rintro (rfl | ⟨y, hy, hs⟩)
        · exact ⟨Occurrence.send m' n, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨y, Finset.mem_insert_of_mem hy, hs⟩
      · rintro ⟨y, hy, hs⟩
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inl hs.symm
        · exact Or.inr ⟨y, hy, hs⟩
  | recv m n =>
    have e : apply c (actOf (.recv m n)) = c := rfl
    rw [e]
    refine ⟨h.wf, ?_, h.dep, ?_, ?_, ?_, ?_⟩
    · intro b j
      rw [Finset.mem_insert, h.minted b j]
      simp only [reduceCtorEq, false_or]
    · intro t
      rw [sk.observedOf_insert_of_silent (fun _ => rfl) S t]
      exact h.observed t
    · intro t b j
      rw [h.held t b j, Finset.mem_insert]
      simp only [reduceCtorEq, false_or]
    · intro t b j
      rw [Finset.mem_insert, h.delivered t b j]
      simp only [reduceCtorEq, false_or]
    · intro m'
      rw [h.mail m', sends_insert_of_silent (x := Occurrence.recv m n) (fun _ h => h) S m']

/-- The machine side and the early reading agree from every invariant
state. -/
theorem admitsFrom_iff :
    ∀ {c : Config P} {S : Finset (Occ P)} (w : List (Occ P)), sk.Inv c S →
      (sk.AdmitsFrom c S w ↔ LegalFrom sk.system.early S w)
  | _, _, [], _ => Iff.rfl
  | c, S, x :: w, h => by
    show (x ∉ S ∧ x ∈ sk.occ ∧ Enabled c (actOf x) ∧ sk.Fits c x ∧
        sk.AdmitsFrom (apply c (actOf x)) (insert x S) w) ↔
      x ∉ S ∧ sk.system.early x S ∧ LegalFrom sk.system.early (insert x S) w
    constructor
    · rintro ⟨hx, hocc, hen, hfit, hw⟩
      exact ⟨hx, (sk.step_iff h hx).mp ⟨hocc, hen, hfit⟩,
        (admitsFrom_iff w (h.step sk hx hen hfit)).mp hw⟩
    · rintro ⟨hx, he, hw⟩
      obtain ⟨hocc, hen, hfit⟩ := (sk.step_iff h hx).mpr he
      exact ⟨hx, hocc, hen, hfit, (admitsFrom_iff w (h.step sk hx hen hfit)).mpr hw⟩

/-- **The bridge.** The runs of a skeleton are the early words of its
fence system: the base machine checks each observation when the
visible occurrence runs. -/
theorem admits_iff_early (w : List (Occ P)) : sk.Admits w ↔ Legal sk.system.early w :=
  sk.admitsFrom_iff w sk.inv_init

/-- **Complete runs are complete late words.** -/
theorem run_iff_late {w : List (Occ P)} (hw : w.toFinset = sk.occ) :
    sk.Admits w ↔ Legal sk.system.late w :=
  (sk.admits_iff_early w).trans (sk.system.complete_iff sk.fence_mem hw)

/-- A prefix of a complete run. -/
def RunPrefix (u : List (Occ P)) : Prop := ∃ v, sk.Admits (u ++ v) ∧ (u ++ v).toFinset = sk.occ

/-- Run prefixes are the prefixes of complete early words. -/
theorem runPrefix_iff (u : List (Occ P)) :
    sk.RunPrefix u ↔ PrefixOfComplete sk.system.early sk.occ u := by
  unfold RunPrefix PrefixOfComplete
  simp only [admits_iff_early]

/-- The skeleton is realized: it has a complete run. -/
def Realized : Prop := sk.RunPrefix []

/-- **Realization is late-reachability of the full skeleton.** -/
theorem realized_iff_reachable : sk.Realized ↔ Reachable sk.system.late sk.occ := by
  constructor
  · rintro ⟨v, hv, hvE⟩
    rw [List.nil_append] at hv hvE
    have := reachable_of_legalFrom Reachable.empty ((sk.run_iff_late hvE).mp hv)
    rwa [Finset.union_empty, hvE] at this
  · intro hR
    obtain ⟨w, hw, hwE⟩ := exists_legal_of_reachable hR
    exact ⟨w, (sk.run_iff_late hwE).mpr hw, hwE⟩

/-- **Semantics (a) on the base machine.** For a realized skeleton the
prefixes of complete runs are exactly the late words. -/
theorem runPrefix_iff_late (hR : sk.Realized) (u : List (Occ P)) :
    sk.RunPrefix u ↔ Legal sk.system.late u := by
  rw [runPrefix_iff]
  exact (sk.system.prefixOfComplete_iff_reachable sk.fence_mem (fun x _ h => h.1)).mpr
    ((sk.realized_iff_reachable).mp hR) u

/-- A run prefix realizes its skeleton. -/
theorem RunPrefix.realized {u : List (Occ P)} (hu : sk.RunPrefix u) : sk.Realized := by
  obtain ⟨v, hv, hvE⟩ := hu
  rw [admits_iff_early] at hv
  have hl := (sk.system.complete_iff sk.fence_mem hvE).mp hv
  have := reachable_of_legalFrom Reachable.empty hl
  rw [Finset.union_empty, hvE] at this
  exact (sk.realized_iff_reachable).mpr this

/-- **The late reading is locally persistent.** With
`runPrefix_iff_late`, the run prefixes of a realized skeleton form an
antimatroid language. -/
theorem runPrefix_locallyPersistent : LocallyPersistent sk.system.late :=
  sk.system.late_locallyPersistent

/-- A prefix of an admitted word is admitted. -/
theorem admitsFrom_append_left :
    ∀ (c : Config P) (S : Finset (Occ P)) (u v : List (Occ P)),
      sk.AdmitsFrom c S (u ++ v) → sk.AdmitsFrom c S u
  | _, _, [], _, _ => trivial
  | _, S, _ :: u, v, ⟨hx, hocc, hen, hfit, hw⟩ =>
      ⟨hx, hocc, hen, hfit, admitsFrom_append_left _ (insert _ S) u v hw⟩

/-- A run prefix is a legal action list of the base machine. -/
theorem RunPrefix.legal {u : List (Occ P)} (hu : sk.RunPrefix u) :
    TwoPlaneRealizability.Legal (init P) (u.map actOf) := by
  obtain ⟨v, hv, -⟩ := hu
  exact sk.admitsFrom_legal _ _ _ (sk.admitsFrom_append_left _ _ u v hv)

/-- **Semantics (b) on the base machine.** The machine prefixes of
support `X`, observations checked as they show, are the basic words of
support `X` of the positive system at `X`. -/
theorem admits_support_iff {X : Finset (Occ P)} {w : List (Occ P)} (hw : w.toFinset = X) :
    sk.Admits w ↔ Basic (sk.system.restrict X).lateGate.family w :=
  (sk.admits_iff_early w).trans (sk.system.early_support_iff hw)

section Commitment

variable [LinearOrder (Occ P)]
  [DecidablePred (family sk.system.late_locallyPersistent).Feasible]

/-- **Sound commitment on the base machine.** Two prefixes of complete
runs are joined by a path of adjacent swaps through run prefixes
exactly when the canonical words of their executed sets agree. -/
theorem runPrefix_connected_iff_canon_eq {u v : List (Occ P)} (hu : sk.RunPrefix u)
    (hv : sk.RunPrefix v) :
    CanonicalWords.Connected (family sk.system.late_locallyPersistent) u v ↔
      CanonicalWords.canon (family sk.system.late_locallyPersistent) u.toFinset =
        CanonicalWords.canon (family sk.system.late_locallyPersistent) v.toFinset :=
  prefix_connected_iff_canon_eq sk.system sk.fence_mem ((sk.runPrefix_iff u).mp hu)
    ((sk.runPrefix_iff v).mp hv)

/-- **The committed word is a run prefix.** -/
theorem canon_runPrefix {u : List (Occ P)} (hu : sk.RunPrefix u) :
    sk.RunPrefix (CanonicalWords.canon (family sk.system.late_locallyPersistent) u.toFinset) := by
  rw [runPrefix_iff]
  exact canon_prefixOfComplete sk.system sk.fence_mem (fun x _ h => h.1)
    ((sk.realized_iff_reachable).mp hu.realized) ((sk.runPrefix_iff u).mp hu)

omit [LinearOrder (Occ P)] [DecidablePred (family sk.system.late_locallyPersistent).Feasible] in
/-- In a realized skeleton, every step of a swap path in the late
family lands on a run prefix. -/
theorem step_runPrefix (hR : sk.Realized) {w w' : List (Occ P)}
    (s : Step (family sk.system.late_locallyPersistent) w w') : sk.RunPrefix w' :=
  (sk.runPrefix_iff_late hR w').mpr (step_legal _ s)

/-- **The switch.** A run prefix is joined by swaps through run prefixes
to the canonical word of its executed set, and that word is a legal
action list of the base machine. -/
theorem RunPrefix.canon {u : List (Occ P)} (hu : sk.RunPrefix u) :
    CanonicalWords.Connected (family sk.system.late_locallyPersistent) u
        (CanonicalWords.canon (family sk.system.late_locallyPersistent) u.toFinset) ∧
      TwoPlaneRealizability.Legal (init P)
        ((CanonicalWords.canon (family sk.system.late_locallyPersistent) u.toFinset).map actOf) :=
  ⟨CanonicalWords.connected_canon _ ((sk.system.late_legal_iff u).mp
      ((sk.runPrefix_iff_late hu.realized u).mp hu)),
    (sk.canon_runPrefix hu).legal⟩

end Commitment

/-! ### Decidability on finite rosters -/

section Decidable

instance (pl : Plane) (s b : P) (n : ℕ) (S : Finset (Occ P)) :
    Decidable (sk.planeHas pl s b n S) := by
  cases pl
  · exact inferInstanceAs (Decidable (∃ r ∈ S, n ≤ sk.contrib s r b))
  · exact inferInstanceAs (Decidable (Occurrence.deliver s b n ∈ S))

instance (m : Report P) : ∀ y, Decidable (IsSendOf m y)
  | .send m' _ => inferInstanceAs (Decidable (m' = m))
  | .mint _ _ => isFalse id
  | .receive _ _ _ => isFalse id
  | .deliver _ _ _ => isFalse id
  | .recv _ _ => isFalse id

instance (m : Report P) (S : Finset (Occ P)) : Decidable (sk.lower m S) :=
  inferInstanceAs (Decidable (∀ b, 1 ≤ m.2.2.2 b → sk.planeHas m.2.2.1 m.1 b (m.2.2.2 b) S))

instance (x : Occ P) (S : Finset (Occ P)) : Decidable (sk.guard x S) := by
  cases x <;> dsimp only [guard] <;> infer_instance

instance (v r : Occ P) : Decidable (sk.fence v r) := by
  cases v <;> dsimp only [fence, Spoils] <;> infer_instance

instance (x : Occ P) (S : Finset (Occ P)) : Decidable (sk.system.early x S) :=
  inferInstanceAs (Decidable ((x ∈ sk.occ ∧ sk.guard x S) ∧ ∀ r ∈ S, ¬sk.fence x r))

instance (c : Config P) (x : Occ P) : Decidable (sk.Fits c x) := by
  cases x <;> dsimp only [Fits] <;> infer_instance

instance decidableAdmitsFrom : ∀ c S w, Decidable (sk.AdmitsFrom c S w)
  | _, _, [] => isTrue trivial
  | c, S, x :: w =>
    haveI := decidableAdmitsFrom (apply c (actOf x)) (insert x S) w
    inferInstanceAs (Decidable (x ∉ S ∧ x ∈ sk.occ ∧ Enabled c (actOf x) ∧ sk.Fits c x ∧
      sk.AdmitsFrom (apply c (actOf x)) (insert x S) w))

instance (w : List (Occ P)) : Decidable (sk.Admits w) := decidableAdmitsFrom sk (init P) ∅ w

end Decidable

end Skeleton

end Bridge

open TwoPlaneRealizability
open FrontierRealizability (czero)

/-! ## The exhibit on two stations -/

section MachineExhibits

/-- Station `1` authors its opener; station `0` may receive it, and
authors an opener that saw nothing. -/
def spoilSk : Skeleton (Fin 2) where
  occ := {.mint 1 1, .receive 0 1 1, .mint 0 1}
  testimony a k := if k = 1 then unitCut a 1 else czero (Fin 2)

/-- **The machine admits a prefix that cannot complete.** Station `1`'s
opener, then station `0`'s opener, then the receipt is a run. The
receipt may also run before station `0`'s opener, and after it that
opener cannot stamp its testimony. -/
theorem spoilSk_runs :
    spoilSk.Admits [.mint 1 1, .mint 0 1, .receive 0 1 1] ∧
      spoilSk.Admits [.mint 1 1, .receive 0 1 1] ∧
      ¬spoilSk.Admits [.mint 1 1, .receive 0 1 1, .mint 0 1] := by
  decide

/-- The receipt is fenced from station `0`'s opener. -/
theorem spoilSk_fence : spoilSk.fence (.mint 0 1) (.receive 0 1 1) := by
  decide

/-- **The machine prefixes are not locally persistent.** The early
words of `spoilSk` are its machine prefixes (`admits_iff_early`).
After station `1`'s opener, the receipt and station `0`'s opener are
both enabled, and the receipt disables the opener. -/
theorem spoilSk_not_locallyPersistent : ¬LocallyPersistent spoilSk.system.early := by
  intro h
  have r1 : Reachable spoilSk.system.early {Occurrence.mint 1 1} := by
    have := Reachable.insert (E := spoilSk.system.early) Reachable.empty
      (Finset.notMem_empty (Occurrence.mint 1 1)) (by decide)
    simpa using this
  have := h _ r1 (.receive 0 1 1) (.mint 0 1) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  revert this
  decide

/-- **Semantics (a) refuses the dead prefix.** The receipt before
station `0`'s opener is a machine prefix and not a run prefix. -/
theorem spoilSk_refused :
    spoilSk.Admits [.mint 1 1, .receive 0 1 1] ∧ ¬spoilSk.RunPrefix [.mint 1 1, .receive 0 1 1] := by
  refine ⟨spoilSk_runs.2.1, fun h => ?_⟩
  have hR : spoilSk.Realized := h.realized
  have hl := (spoilSk.runPrefix_iff_late hR _).mp h
  obtain ⟨-, -, -, ⟨-, hf⟩, -⟩ := hl
  exact absurd (hf (.mint 0 1) spoilSk_fence) (by decide)

/-- The skeleton is realized. -/
theorem spoilSk_realized : spoilSk.Realized :=
  ⟨[.mint 1 1, .mint 0 1, .receive 0 1 1], spoilSk_runs.1, by decide⟩

end MachineExhibits

end FenceBridge

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FenceBridge.Skeleton.guard_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.guard_mono

/-- info: 'MinervaOrder.FenceBridge.Skeleton.fence_irrefl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.fence_irrefl

/-- info: 'MinervaOrder.FenceBridge.Skeleton.fence_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.fence_mem

/-- info: 'MinervaOrder.FenceBridge.Skeleton.fence_mint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.fence_mint

/-- info: 'MinervaOrder.FenceBridge.Skeleton.admitsFrom_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.admitsFrom_legal

/-- info: 'MinervaOrder.FenceBridge.Skeleton.inv_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.inv_init

/-- info: 'MinervaOrder.FenceBridge.Skeleton.succ_eq_iff_precedes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.succ_eq_iff_precedes

/-- info: 'MinervaOrder.FenceBridge.Skeleton.observedOf_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.observedOf_insert

/-- info: 'MinervaOrder.FenceBridge.Skeleton.observedOf_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.observedOf_apply

/-- info: 'MinervaOrder.FenceBridge.Skeleton.le_observedOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.le_observedOf_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.mintKnow_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.mintKnow_eq_sup

/-- info: 'MinervaOrder.FenceBridge.Skeleton.mintKnow_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.mintKnow_eq_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.le_planeCut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.le_planeCut_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.step_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.observedOf_insert_of_silent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.observedOf_insert_of_silent

/-- info: 'MinervaOrder.FenceBridge.Skeleton.sends_insert_of_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.sends_insert_of_silent

/-- info: 'MinervaOrder.FenceBridge.Skeleton.Inv.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.Inv.step

/-- info: 'MinervaOrder.FenceBridge.Skeleton.admitsFrom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.admitsFrom_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.admits_iff_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.admits_iff_early

/-- info: 'MinervaOrder.FenceBridge.Skeleton.run_iff_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.run_iff_late

/-- info: 'MinervaOrder.FenceBridge.Skeleton.runPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.runPrefix_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.realized_iff_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.realized_iff_reachable

/-- info: 'MinervaOrder.FenceBridge.Skeleton.runPrefix_iff_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.runPrefix_iff_late

/-- info: 'MinervaOrder.FenceBridge.Skeleton.RunPrefix.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.RunPrefix.realized

/-- info: 'MinervaOrder.FenceBridge.Skeleton.runPrefix_locallyPersistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.runPrefix_locallyPersistent

/-- info: 'MinervaOrder.FenceBridge.Skeleton.admitsFrom_append_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.admitsFrom_append_left

/-- info: 'MinervaOrder.FenceBridge.Skeleton.RunPrefix.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.RunPrefix.legal

/-- info: 'MinervaOrder.FenceBridge.Skeleton.admits_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.admits_support_iff

/-- info: 'MinervaOrder.FenceBridge.Skeleton.runPrefix_connected_iff_canon_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.runPrefix_connected_iff_canon_eq

/-- info: 'MinervaOrder.FenceBridge.Skeleton.canon_runPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.canon_runPrefix

/-- info: 'MinervaOrder.FenceBridge.Skeleton.step_runPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.step_runPrefix

/-- info: 'MinervaOrder.FenceBridge.Skeleton.RunPrefix.canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.Skeleton.RunPrefix.canon

/-- info: 'MinervaOrder.FenceBridge.spoilSk_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.spoilSk_runs

/-- info: 'MinervaOrder.FenceBridge.spoilSk_fence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.spoilSk_fence

/-- info: 'MinervaOrder.FenceBridge.spoilSk_not_locallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.spoilSk_not_locallyPersistent

/-- info: 'MinervaOrder.FenceBridge.spoilSk_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.spoilSk_refused

/-- info: 'MinervaOrder.FenceBridge.spoilSk_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceBridge.spoilSk_realized

end MinervaOrder

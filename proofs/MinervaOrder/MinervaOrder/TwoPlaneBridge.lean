/-
The receipt-to-delivery bridge, exact (S816 intake).

The S813 module owed the FPLS receipt-to-delivery bridge as a
theorem. audited the premise and returned a sharper target:
the seven FPLS clauses are one engineer's cut of a construction's
needs, not a minimal premise, and the exact condition is local. This
module lands that exact condition for the split testimony machine.

The theorem pair. Fix a witness run in an evidence fiber. A
candidate delivery family is a *closed floor* for that witness when
four checkable clauses hold: the observer row equals the witness's
own delivery row (evidence fixes it); every row sits below the
witness's receipt row; every row dominates the testimony of each
index it covers; and every row dominates the delivery-plane report
thresholds its station spoke into the evidence. `endpoint_closedFloor`
proves every fiber run's delivery endpoint is a closed floor over
itself. `closedFloor_replay` proves the converse construction: every
closed floor over a witness is attained exactly by a same-evidence
run that also preserves the witness's receipt endpoint, authored
count, and testimony table. `attainable_iff_closedFloor` packages
the exchange: the attainable endpoint pairs of a fiber are exactly
the pairs (witness receipt row, closed floor over that witness).

The construction is the report's two licensed moves,
mechanized. Thinning deletes every hidden delivery outside the
floor, every hidden delivery-plane report the floor cannot support,
and every hidden report receipt; a simulation invariant carries the
thinned run beside the witness with the hidden delivery rows clamped
at the floor. Insertion appends hidden just-in-time object receipts
and deliveries until each hidden row reaches the floor;
`dominated_insertion` is that phase alone, and it is the machine's
own proof of the report's transport axiom `PD`: the receive door
admits any authored event, so closure and domination are the whole
insertion premise. The append schedule exists because legal
testimony admits no mutual citation (`noMutualCitation_runOn`), so a
least-testimony pending event always has its coverage.

Why this settles the audit shape: in this base machine nothing reads
a hidden delivery row except the deliver gate and the delivery-plane
send door, so FPLS holds structurally and the bridge needs no
premise beyond the floor clauses. The premise earns clauses only
under language extensions (queue-empty atoms, lag bounds,
delivery-visible side effects), and those live outside this machine.

Non-claims. No extension carrier is mechanized here: the
per-clause independence table (guarded reception, eager endpoints,
routed-only transport, dependency holes, hidden-mode witnesses,
one-shot exclusivity) is pinned at carrier size by the Rust twin
(`minerva/src/metis/tests/history/bridge_audit.rs`), not kernel-checked. The
canonical hidden-testimony envelope, the C1-C5 least fixed point,
and the joint two-plane minimum stay owed to the S813 list; this
module reduces the owed bridge to computing a least closed floor.
The graded (partial-separability) calculus is consumer-gated with
the report. These declarations prove no property of the shipped Rust
mechanisms, and this file is the authority on quantifier scope at
arbitrary size.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MinervaOrder.TwoPlaneRealizability

namespace MinervaOrder
namespace TwoPlaneRealizability

open FrontierRealizability (Cut cjoin czero le_cjoin_left le_cjoin_right
  cjoin_le czero_le)

/-! ## Run composition

Legality, the run map, and evidence all split across list append.
The S813 module never needed these; the bridge builds its witness in
two phases and joins them here. -/

section Composition

variable {P : Type*} [DecidableEq P]

theorem runOn_append (c : Config P) (l₁ l₂ : List (Act P)) :
    runOn c (l₁ ++ l₂) = runOn (runOn c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons act tr ih => exact ih (apply c act)

theorem legal_append (c : Config P) (l₁ l₂ : List (Act P)) :
    Legal c (l₁ ++ l₂) ↔ Legal c l₁ ∧ Legal (runOn c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [Legal, runOn]
  | cons act tr ih =>
      show Enabled c act ∧ Legal (apply c act) (tr ++ l₂) ↔ _
      rw [ih (apply c act)]
      exact and_assoc.symm

theorem evidence_append (o : P) (c : Config P) (l₁ l₂ : List (Act P)) :
    evidence o c (l₁ ++ l₂)
      = evidence o c l₁ ++ evidence o (runOn c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons act tr ih =>
      show (view o c act).toList ++ evidence o (apply c act) (tr ++ l₂)
        = ((view o c act).toList ++ evidence o (apply c act) tr) ++ _
      rw [ih (apply c act), List.append_assoc]
      rfl

end Composition

/-! ## Citation acyclicity

Legal testimony admits no mutual citation: two distinct events never
each cover the other's index. The bridge's insertion schedule leans
on this once, to break a tie between least-testimony pending events.
The fact is not a `WF` clause; it is carried here as its own
invariant with its own short preservation. -/

section Acyclicity

variable {P : Type*} [DecidableEq P]

/-- No two distinct authored events cite each other. -/
def NoMutualCitation (c : Config P) : Prop :=
  ∀ a k b j, 1 ≤ k → k ≤ c.minted a → 1 ≤ j → j ≤ c.minted b →
    (a, k) ≠ (b, j) → j ≤ c.dep a k b → ¬ k ≤ c.dep b j a

omit [DecidableEq P] in
private theorem noMutualCitation_init : NoMutualCitation (init P) := by
  intro a k _ _ hk1 hk _ _ _ _
  exact absurd (le_trans hk1 hk) (by simp [init])

private theorem noMutualCitation_apply {c : Config P} (h : WF c)
    (hnm : NoMutualCitation c) {act : Act P} (_ : Enabled c act) :
    NoMutualCitation (apply c act) := by
  cases act with
  | mint a =>
      intro a' k' b' j' hk1 hk hj1 hj hne hcite
      simp only [apply] at hk hj hcite ⊢
      have hkold : ¬(a' = a ∧ k' = c.minted a + 1) →
          k' ≤ c.minted a' := by
        intro hnot
        by_cases haa : a' = a
        · subst haa
          rw [if_pos rfl] at hk
          rcases Nat.lt_or_ge k' (c.minted a' + 1) with hlt | hge
          · omega
          · exact absurd ⟨rfl, by omega⟩ hnot
        · rwa [if_neg haa] at hk
      have hjold : ¬(b' = a ∧ j' = c.minted a + 1) →
          j' ≤ c.minted b' := by
        intro hnot
        by_cases hba : b' = a
        · subst hba
          rw [if_pos rfl] at hj
          rcases Nat.lt_or_ge j' (c.minted b' + 1) with hlt | hge
          · omega
          · exact absurd ⟨rfl, by omega⟩ hnot
        · rwa [if_neg hba] at hj
      by_cases ha' : a' = a ∧ k' = c.minted a + 1
      · by_cases hb' : b' = a ∧ j' = c.minted a + 1
        · obtain ⟨rfl, hk2⟩ := ha'
          obtain ⟨rfl, hj2⟩ := hb'
          exact absurd (by rw [hk2, hj2]) hne
        · obtain ⟨rfl, rfl⟩ := ha'
          rw [if_neg hb']
          have hbound := h.dep_bounded b' j' hj1 (hjold hb') a'
          omega
      · rw [if_neg ha'] at hcite
        by_cases hb' : b' = a ∧ j' = c.minted a + 1
        · obtain ⟨rfl, rfl⟩ := hb'
          have hbound := h.dep_bounded a' k' hk1 (hkold ha') b'
          omega
        · rw [if_neg hb']
          exact hnm a' k' b' j' hk1 (hkold ha') hj1 (hjold hb')
            hne hcite
  | receive s a k => exact hnm
  | deliver s a k => exact hnm
  | send s d pl v => exact hnm
  | recv d s pl v => exact hnm

/-- Citation acyclicity along every legal run from a well-formed,
acyclic start. -/
theorem noMutualCitation_runOn {c : Config P} (h : WF c)
    (hnm : NoMutualCitation c) {tr : List (Act P)}
    (hl : Legal c tr) : NoMutualCitation (runOn c tr) := by
  induction tr generalizing c with
  | nil => exact hnm
  | cons act tr ih =>
      exact ih (wf_apply h hl.1) (noMutualCitation_apply h hnm hl.1)
        hl.2

end Acyclicity

/-! ## The closed floor

The exact bridge premise for this machine, relative to one witness
run: four clauses, each checkable against the witness endpoint
alone. Clause one is the observer boundary (evidence fixes the
observer row; the bridge neither thins nor grows it). Clause two is
the plane order against the chosen receipt endpoint. Clause three is
testimony closure, the endpoint-ideal condition. Clause four seeds
the floor with the delivery-plane report thresholds the evidence
already carries. Nothing else is asked: no lower bound on hidden
lag, no report grammar beyond the machine's own truthful lower-bound
doors, no transport axiom. -/

section Floor

variable {P : Type*} [DecidableEq P]

/-- A candidate delivery family that the fiber can realize beside
the witness's receipt endpoint. `c` is the witness endpoint
configuration. -/
structure ClosedFloor (o : P) (E : List (Atom P)) (c : Config P)
    (Q : P → Cut P) : Prop where
  /-- The observer row is evidence-fixed: the bridge may not thin or
  grow the observer. -/
  observer_exact : Q o = c.delivered o
  /-- The floor sits below the witness receipt endpoint, row by
  row. -/
  below_receipt : ∀ s, Q s ≤ c.observed s
  /-- Every row dominates the testimony of each index it covers: the
  floor is a testimony ideal. -/
  floor_closed : ∀ s a k, 1 ≤ k → k ≤ Q s a → c.dep a k ≤ Q s
  /-- Every row dominates its station's delivery-plane report
  thresholds in the evidence. -/
  seeded : ∀ s, reportRow .delivery E s ≤ Q s

/-- Necessity: every fiber run's delivery endpoint is a closed floor
over that run. All four clauses are S813 invariants read at the
endpoint. -/
theorem endpoint_closedFloor {o : P} {E : List (Atom P)}
    {tr : List (Act P)} (htr : tr ∈ Fib o E) :
    ClosedFloor o E (runOn (init P) tr)
      ((runOn (init P) tr).delivered) := by
  have hwf := wf_runOn (wf_init (P := P)) htr.1
  refine ⟨rfl, hwf.delivered_le_observed, hwf.delivered_closed,
    fun s => ?_⟩
  have := reportRow_le_planeCut (o := o) (wf_init (P := P)) htr.1
    .delivery s
  rwa [htr.2] at this

end Floor

/-! ## Thinning

Delete every hidden delivery outside the floor, every hidden
delivery-plane report the floor cannot support, and every hidden
report receipt. The invariant carries the thinned run beside the
witness: every field agrees except the hidden delivery rows, which
sit clamped at the floor, and the mail plane, which drops exactly
the unsupported hidden delivery reports. Kept actions stay enabled
because nothing else in the machine reads a hidden delivery row. -/

section Thinning

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Which mail survives thinning: everything except a hidden
delivery-plane report whose threshold the floor cannot support. -/
private def keepMail (o : P) (Q : P → Cut P)
    (m : P × P × Plane × Cut P) : Bool :=
  decide (m.1 = o ∨ m.2.2.1 = Plane.receipt ∨ m.2.2.2 ≤ Q m.1)

/-- Which actions survive thinning. -/
private def keepAct (o : P) (Q : P → Cut P) : Act P → Bool
  | .deliver s a k => decide (s = o ∨ k ≤ Q s a)
  | .send s d pl v => keepMail o Q (s, d, pl, v)
  | .recv d _ _ _ => decide (d = o)
  | _ => true

/-- The thinning simulation invariant: `c'` runs beside `c` with the
hidden delivery rows clamped at the floor. -/
private structure ThinInv (o : P) (Q : P → Cut P)
    (c c' : Config P) : Prop where
  minted_eq : c'.minted = c.minted
  dep_eq : c'.dep = c.dep
  observed_eq : c'.observed = c.observed
  held_eq : c'.held = c.held
  delivered_obs : c'.delivered o = c.delivered o
  delivered_min : ∀ s, s ≠ o → ∀ a,
    c'.delivered s a = min (c.delivered s a) (Q s a)
  mail_eq : c'.mail = c.mail.filter (keepMail o Q)

private theorem thinInv_init (o : P) (Q : P → Cut P) :
    ThinInv o Q (init P) (init P) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

/-- One thinned run beside one witness run: legality, the clamped
invariant, and evidence equality, by one induction. The closure
hypothesis speaks the final testimony table; the report hypothesis
speaks the remaining evidence. -/
private theorem thin_run {o : P} {Q : P → Cut P} :
    ∀ (tr : List (Act P)) (c c' : Config P), WF c →
      ThinInv o Q c c' → Legal c tr →
      (∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a →
        k ≤ (runOn c tr).minted a → (runOn c tr).dep a k ≤ Q s) →
      (∀ s v, Atom.report s Plane.delivery v ∈ evidence o c tr →
        v ≤ Q s) →
      Legal c' (tr.filter (keepAct o Q)) ∧
        ThinInv o Q (runOn c tr)
          (runOn c' (tr.filter (keepAct o Q))) ∧
        evidence o c' (tr.filter (keepAct o Q)) = evidence o c tr
  | [], _, _, _, hinv, _, _, _ => ⟨trivial, hinv, rfl⟩
  | act :: tr, c, c', hwf, hinv, hl, hcl, hrep => by
    have hwf' := wf_apply hwf hl.1
    have hcl' : ∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a →
        k ≤ (runOn (apply c act) tr).minted a →
        (runOn (apply c act) tr).dep a k ≤ Q s := hcl
    have hrep' : ∀ s v,
        Atom.report s Plane.delivery v ∈
          evidence o (apply c act) tr → v ≤ Q s := by
      intro s v hv
      refine hrep s v ?_
      show Atom.report s Plane.delivery v ∈
        (view o c act).toList ++ evidence o (apply c act) tr
      exact List.mem_append_right _ hv
    -- Testimony of an already-minted event, read at the run's end.
    have hdepc : ∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a →
        k ≤ c.minted a → c.dep a k ≤ Q s := by
      intro s hs a k hk1 hkQ hkm
      have hme := minted_le_runOn c (act :: tr) a
      have hde := dep_runOn_eq c (act :: tr) (a := a) (k := k) hkm
      have := hcl s hs a k hk1 hkQ (le_trans hkm hme)
      rwa [hde] at this
    cases act with
    | mint a =>
        rw [show (Act.mint a :: tr).filter (keepAct o Q)
          = Act.mint a :: tr.filter (keepAct o Q) from rfl]
        have hinv' : ThinInv o Q (apply c (.mint a))
            (apply c' (.mint a)) := by
          obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
          have hknow : mintKnow c' a = mintKnow c a := by
            unfold mintKnow
            rw [ho]
          refine ⟨?_, ?_, ?_, hh, hdo, hdm, hml⟩
          · funext b
            simp only [apply]
            rw [hm]
          · funext b k
            simp only [apply]
            rw [hm, hd, hknow]
          · funext b
            simp only [apply]
            rw [ho, hknow]
        obtain ⟨hltl, hinv'', hev⟩ :=
          thin_run tr (apply c (.mint a)) (apply c' (.mint a))
            hwf' hinv' hl.2 hcl' hrep'
        refine ⟨⟨trivial, hltl⟩, hinv'', ?_⟩
        show (view o c' (.mint a)).toList ++ _ = _
        rw [show view o c' (.mint a) = view o c (.mint a) from rfl,
          hev]
        rfl
    | receive s a k =>
        rw [show (Act.receive s a k :: tr).filter (keepAct o Q)
          = Act.receive s a k :: tr.filter (keepAct o Q) from rfl]
        have hen' : Enabled c' (Act.receive s a k) :=
          ⟨hl.1.1, by rw [hinv.minted_eq]; exact hl.1.2⟩
        have hinv' : ThinInv o Q (apply c (.receive s a k))
            (apply c' (.receive s a k)) := by
          obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
          refine ⟨hm, hd, ?_, ?_, hdo, hdm, hml⟩
          · funext b
            simp only [apply]
            rw [ho, hd]
          · funext t b j
            simp only [apply]
            rw [hh]
        obtain ⟨hltl, hinv'', hev⟩ :=
          thin_run tr (apply c (.receive s a k))
            (apply c' (.receive s a k)) hwf' hinv' hl.2 hcl' hrep'
        refine ⟨⟨hen', hltl⟩, hinv'', ?_⟩
        show (view o c' (.receive s a k)).toList ++ _ = _
        have hv : view o c' (.receive s a k)
            = view o c (.receive s a k) := by
          show (if s = o then some (Atom.received a k (c'.dep a k))
            else none) = (if s = o then some (Atom.received a k
              (c.dep a k)) else none)
          rw [hinv.dep_eq]
        rw [hv, hev]
        rfl
    | deliver s a k =>
        have hen := hl.1
        have hheld : c.held s a k = true := hen.1
        have hcont : k = c.delivered s a + 1 := hen.2.1
        have hcov : ∀ b, b ≠ a → c.dep a k b ≤ c.delivered s b :=
          hen.2.2
        have hk1 : 1 ≤ k := (hwf.held_minted s a k hheld).1
        have hkm : k ≤ c.minted a := (hwf.held_minted s a k hheld).2
        by_cases hk : s = o ∨ k ≤ Q s a
        · have hkeep : keepAct o Q (Act.deliver s a k) = true :=
            decide_eq_true hk
          rw [List.filter_cons, if_pos hkeep]
          have hen' : Enabled c' (Act.deliver s a k) := by
            refine ⟨by rw [hinv.held_eq]; exact hheld, ?_, ?_⟩
            · by_cases hs : s = o
              · subst hs
                rw [hinv.delivered_obs]
                exact hcont
              · have hkQ : k ≤ Q s a := hk.resolve_left hs
                rw [hinv.delivered_min s hs a]
                omega
            · intro b hb
              rw [hinv.dep_eq]
              by_cases hs : s = o
              · subst hs
                rw [hinv.delivered_obs]
                exact hcov b hb
              · have hkQ : k ≤ Q s a := hk.resolve_left hs
                rw [hinv.delivered_min s hs b]
                have hQ : c.dep a k b ≤ Q s b :=
                  hdepc s hs a k hk1 hkQ hkm b
                have := hcov b hb
                omega
          have hinv' : ThinInv o Q (apply c (.deliver s a k))
              (apply c' (.deliver s a k)) := by
            obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
            refine ⟨hm, hd, ho, hh, ?_, ?_, hml⟩
            · simp only [apply]
              by_cases hos : o = s
              · rw [if_pos hos, if_pos hos, ← hos, hd, hdo]
              · rw [if_neg hos, if_neg hos]
                exact hdo
            · intro t ht b
              simp only [apply]
              by_cases hts : t = s
              · subst hts
                rw [if_pos rfl, if_pos rfl]
                have hkQ : k ≤ Q t a := by
                  rcases hk with hso | hkQ
                  · exact absurd hso ht
                  · exact hkQ
                have h1 := hdm t ht b
                have h2 : c.dep a k b ≤ Q t b :=
                  hdepc t ht a k hk1 hkQ hkm b
                show max (c'.delivered t b) (c'.dep a k b)
                  = min (max (c.delivered t b) (c.dep a k b))
                      (Q t b)
                rw [hd]
                omega
              · rw [if_neg hts, if_neg hts]
                exact hdm t ht b
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.deliver s a k))
              (apply c' (.deliver s a k)) hwf' hinv' hl.2 hcl' hrep'
          refine ⟨⟨hen', hltl⟩, hinv'', ?_⟩
          show (view o c' (.deliver s a k)).toList ++ _ = _
          have hv : view o c' (.deliver s a k)
              = view o c (.deliver s a k) := by
            show (if s = o then some (Atom.applied a k (c'.dep a k))
              else none) = (if s = o then some (Atom.applied a k
                (c.dep a k)) else none)
            rw [hinv.dep_eq]
          rw [hv, hev]
          rfl
        · have hso : s ≠ o := fun h => hk (Or.inl h)
          have hkQ : ¬ k ≤ Q s a := fun h => hk (Or.inr h)
          have hkeep : keepAct o Q (Act.deliver s a k) = false :=
            decide_eq_false hk
          rw [List.filter_cons, if_neg (by rw [hkeep]; exact
            Bool.false_ne_true)]
          have hinv' : ThinInv o Q (apply c (.deliver s a k)) c' := by
            obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
            refine ⟨hm, hd, ho, hh, ?_, ?_, hml⟩
            · show c'.delivered o = (apply c (.deliver s a k)).delivered o
              simp only [apply]
              rw [if_neg (fun hos => hso hos.symm)]
              exact hdo
            · intro t ht b
              show c'.delivered t b
                = min (((apply c (.deliver s a k)).delivered t) b)
                  (Q t b)
              simp only [apply]
              by_cases hts : t = s
              · subst hts
                rw [if_pos rfl]
                have h1 := hdm t ht b
                show c'.delivered t b
                  = min (max (c.delivered t b) (c.dep a k b))
                      (Q t b)
                by_cases hba : b = a
                · subst hba
                  have hown := hwf.dep_own b k hk1 hkm
                  omega
                · have h2 := hcov b hba
                  omega
              · rw [if_neg hts]
                exact hdm t ht b
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.deliver s a k)) c'
              hwf' hinv' hl.2 hcl' hrep'
          refine ⟨hltl, hinv'', ?_⟩
          rw [hev]
          show _ = (view o c (.deliver s a k)).toList ++ _
          have hv : view o c (.deliver s a k) = none := by
            show (if s = o then some (Atom.applied a k (c.dep a k))
              else none) = none
            rw [if_neg hso]
          rw [hv]
          rfl
    | send s d pl v =>
        cases hkb : keepMail o Q (s, d, pl, v) with
        | true =>
          have hkeep : keepAct o Q (Act.send s d pl v) = true := hkb
          rw [List.filter_cons, if_pos hkeep]
          have hkprop : s = o ∨ pl = Plane.receipt ∨ v ≤ Q s :=
            of_decide_eq_true hkb
          have hen' : Enabled c' (Act.send s d pl v) := by
            intro b
            have horig := hl.1 b
            cases pl with
            | receipt =>
                show v b ≤ c'.observed s b
                rw [hinv.observed_eq]
                exact horig
            | delivery =>
                show v b ≤ c'.delivered s b
                by_cases hs : s = o
                · subst hs
                  rw [hinv.delivered_obs]
                  exact horig
                · have hvQ : v ≤ Q s := by
                    rcases hkprop with hso | hpl | hvQ
                    · exact absurd hso hs
                    · exact absurd hpl (by simp)
                    · exact hvQ
                  rw [hinv.delivered_min s hs b]
                  have h1 : v b ≤ c.delivered s b := horig
                  have h2 : v b ≤ Q s b := hvQ b
                  omega
          have hinv' : ThinInv o Q (apply c (.send s d pl v))
              (apply c' (.send s d pl v)) := by
            obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
            refine ⟨hm, hd, ho, hh, hdo, hdm, ?_⟩
            show (s, d, pl, v) :: c'.mail
              = ((s, d, pl, v) :: c.mail).filter (keepMail o Q)
            rw [List.filter_cons, if_pos hkb, hml]
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.send s d pl v))
              (apply c' (.send s d pl v)) hwf' hinv' hl.2 hcl' hrep'
          refine ⟨⟨hen', hltl⟩, hinv'', ?_⟩
          show (view o c' (.send s d pl v)).toList ++ _ = _
          rw [show view o c' (.send s d pl v)
            = view o c (.send s d pl v) from rfl, hev]
          rfl
        | false =>
          have hkeep : keepAct o Q (Act.send s d pl v) = false := hkb
          rw [List.filter_cons, if_neg (by rw [hkeep]; exact
            Bool.false_ne_true)]
          have hso : s ≠ o := by
            intro hs
            exact absurd (of_decide_eq_false hkb)
              (fun hno => hno (Or.inl hs))
          have hinv' : ThinInv o Q (apply c (.send s d pl v)) c' := by
            obtain ⟨hm, hd, ho, hh, hdo, hdm, hml⟩ := hinv
            refine ⟨hm, hd, ho, hh, hdo, hdm, ?_⟩
            show c'.mail
              = ((s, d, pl, v) :: c.mail).filter (keepMail o Q)
            rw [List.filter_cons, if_neg (by rw [hkb]; exact
              Bool.false_ne_true), hml]
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.send s d pl v)) c'
              hwf' hinv' hl.2 hcl' hrep'
          refine ⟨hltl, hinv'', ?_⟩
          rw [hev]
          show _ = (view o c (.send s d pl v)).toList ++ _
          have hv : view o c (.send s d pl v) = none := by
            show (if s = o then some (Atom.sent d pl v) else none)
              = none
            rw [if_neg hso]
          rw [hv]
          rfl
    | recv d s pl v =>
        by_cases hd : d = o
        · have hkeep : keepAct o Q (Act.recv d s pl v) = true :=
            decide_eq_true hd
          rw [List.filter_cons, if_pos hkeep]
          have hen' : Enabled c' (Act.recv d s pl v) := by
            show (s, d, pl, v) ∈ c'.mail
            rw [hinv.mail_eq, List.mem_filter]
            refine ⟨hl.1, ?_⟩
            cases pl with
            | receipt =>
                exact decide_eq_true (Or.inr (Or.inl rfl))
            | delivery =>
                have hvatom : Atom.report s Plane.delivery v
                    ∈ evidence o c
                      (Act.recv d s Plane.delivery v :: tr) := by
                  show Atom.report s Plane.delivery v ∈
                    (view o c (Act.recv d s Plane.delivery v)).toList
                      ++ evidence o
                        (apply c (Act.recv d s Plane.delivery v)) tr
                  have hv : view o c (Act.recv d s Plane.delivery v)
                      = some (Atom.report s Plane.delivery v) := by
                    show (if d = o
                      then some (Atom.report s Plane.delivery v)
                      else none) = _
                    rw [if_pos hd]
                  rw [hv]
                  exact List.mem_append_left _ (by simp)
                exact decide_eq_true
                  (Or.inr (Or.inr (hrep s v hvatom)))
          have hinv' : ThinInv o Q (apply c (.recv d s pl v))
              (apply c' (.recv d s pl v)) := hinv
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.recv d s pl v))
              (apply c' (.recv d s pl v)) hwf' hinv' hl.2 hcl' hrep'
          refine ⟨⟨hen', hltl⟩, hinv'', ?_⟩
          show (view o c' (.recv d s pl v)).toList ++ _ = _
          rw [show view o c' (.recv d s pl v)
            = view o c (.recv d s pl v) from rfl, hev]
          rfl
        · have hkeep : keepAct o Q (Act.recv d s pl v) = false :=
            decide_eq_false hd
          rw [List.filter_cons, if_neg (by rw [hkeep]; exact
            Bool.false_ne_true)]
          have hinv' : ThinInv o Q (apply c (.recv d s pl v)) c' :=
            hinv
          obtain ⟨hltl, hinv'', hev⟩ :=
            thin_run tr (apply c (.recv d s pl v)) c'
              hwf' hinv' hl.2 hcl' hrep'
          refine ⟨hltl, hinv'', ?_⟩
          rw [hev]
          show _ = (view o c (.recv d s pl v)).toList ++ _
          have hv : view o c (.recv d s pl v) = none := by
            show (if d = o then some (Atom.report s pl v) else none)
              = none
            rw [if_neg hd]
          rw [hv]
          rfl

end Thinning

/-! ## Insertion

Raise every hidden delivery row from below the floor to the floor by
appending hidden just-in-time object receipts and deliveries. The
receive door admits any authored event, so the machine proves the
 transport axiom `PD` rather than assuming it; testimony
domination keeps the receipt endpoint fixed, and citation
acyclicity yields the schedule: a pending event of least total
testimony always has its coverage. -/

section Insertion

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- The total distance from the hidden delivery rows to the floor. -/
private def deficit (o : P) (Q : P → Cut P) (c : Config P) : ℕ :=
  ∑ s ∈ Finset.univ.erase o, ∑ a : P, (Q s a - c.delivered s a)

private theorem raise_floor_aux {o : P} {Q : P → Cut P} :
    ∀ (n : ℕ) (c : Config P), WF c → NoMutualCitation c →
      deficit o Q c ≤ n →
      (∀ s, s ≠ o → Q s ≤ c.observed s) →
      (∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a → c.dep a k ≤ Q s) →
      (∀ s, s ≠ o → c.delivered s ≤ Q s) →
      ∃ tail, Legal c tail ∧ evidence o c tail = [] ∧
        (runOn c tail).observed = c.observed ∧
        (runOn c tail).delivered o = c.delivered o ∧
        (∀ s, s ≠ o → (runOn c tail).delivered s = Q s) ∧
        (runOn c tail).minted = c.minted ∧
        (runOn c tail).dep = c.dep := by
  intro n
  induction n with
  | zero =>
      intro c _ _ hdef _ _ hstart
      refine ⟨[], trivial, rfl, rfl, rfl, ?_, rfl, rfl⟩
      intro s hs
      show c.delivered s = Q s
      funext a
      have hterm : Q s a - c.delivered s a = 0 := by
        by_contra hne
        have hsum : 0 < ∑ x : P, (Q s x - c.delivered s x) :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨a, Finset.mem_univ a, Nat.pos_of_ne_zero hne⟩
        have hle : (∑ x : P, (Q s x - c.delivered s x))
            ≤ deficit o Q c :=
          Finset.single_le_sum
            (f := fun t => ∑ x : P, (Q t x - c.delivered t x))
            (fun _ _ => Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)
        omega
      have hub : c.delivered s a ≤ Q s a := hstart s hs a
      omega
  | succ n ih =>
      intro c hwf hnm hdef hbelow hclosed hstart
      by_cases hzero : deficit o Q c = 0
      · exact ih c hwf hnm (by omega) hbelow hclosed hstart
      · -- A hidden station with a pending index exists.
        have hex : ∃ s, s ≠ o ∧ ∃ a, c.delivered s a < Q s a := by
          by_contra hno
          refine hzero (Finset.sum_eq_zero ?_)
          intro s hs
          obtain ⟨hs', _⟩ := Finset.mem_erase.mp hs
          refine Finset.sum_eq_zero fun a _ => ?_
          have hle : ¬ c.delivered s a < Q s a := fun hlt =>
            hno ⟨s, hs', a, hlt⟩
          omega
        obtain ⟨s, hs, hpend⟩ := hex
        -- The pending set at `s`, and its least-testimony member.
        have hNne : (Finset.univ.filter
            (fun a => c.delivered s a < Q s a)).Nonempty := by
          obtain ⟨a, ha⟩ := hpend
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
        obtain ⟨a₀, ha₀N, hmin⟩ :=
          (Finset.univ.filter
            (fun a => c.delivered s a < Q s a)).exists_min_image
            (fun a => ∑ b : P, c.dep a (c.delivered s a + 1) b) hNne
        have ha₀ : c.delivered s a₀ < Q s a₀ :=
          (Finset.mem_filter.mp ha₀N).2
        have hk₀1 : 1 ≤ c.delivered s a₀ + 1 := by omega
        have hk₀Q : c.delivered s a₀ + 1 ≤ Q s a₀ := by omega
        have hk₀m : c.delivered s a₀ + 1 ≤ c.minted a₀ :=
          le_trans (le_trans hk₀Q (hbelow s hs a₀))
            (hwf.no_future s a₀)
        have hdepQ : c.dep a₀ (c.delivered s a₀ + 1) ≤ Q s :=
          hclosed s hs a₀ (c.delivered s a₀ + 1) hk₀1 hk₀Q
        -- Coverage of the chosen event by the current row.
        have hcov : ∀ b, b ≠ a₀ →
            c.dep a₀ (c.delivered s a₀ + 1) b ≤ c.delivered s b := by
          intro b hb
          by_contra hgt
          have hjm : c.dep a₀ (c.delivered s a₀ + 1) b
              ≤ c.minted b :=
            hwf.dep_bounded a₀ (c.delivered s a₀ + 1) hk₀1 hk₀m b
          have hkbm : c.delivered s b + 1 ≤ c.minted b := by omega
          have hbN : b ∈ Finset.univ.filter
              (fun x => c.delivered s x < Q s x) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            have hQb : c.dep a₀ (c.delivered s a₀ + 1) b ≤ Q s b :=
              hdepQ b
            omega
          have hdepb : c.dep b (c.delivered s b + 1)
              ≤ c.dep a₀ (c.delivered s a₀ + 1) :=
            hwf.dep_closed a₀ (c.delivered s a₀ + 1) hk₀1 hk₀m b
              (c.delivered s b + 1) (by omega) (by omega)
          have hsumle : (∑ x : P, c.dep b (c.delivered s b + 1) x)
              ≤ ∑ x : P, c.dep a₀ (c.delivered s a₀ + 1) x :=
            Finset.sum_le_sum fun x _ => hdepb x
          have hsumeq : (∑ x : P, c.dep b (c.delivered s b + 1) x)
              = ∑ x : P, c.dep a₀ (c.delivered s a₀ + 1) x :=
            le_antisymm hsumle (hmin b hbN)
          have hpt := (Finset.sum_eq_sum_iff_of_le
            (fun x _ => hdepb x)).mp hsumeq
          have h1 := hpt a₀ (Finset.mem_univ a₀)
          have h2 := hpt b (Finset.mem_univ b)
          have howna := hwf.dep_own a₀ (c.delivered s a₀ + 1)
            hk₀1 hk₀m
          have hownb := hwf.dep_own b (c.delivered s b + 1)
            (by omega) hkbm
          have hne' : (a₀, c.delivered s a₀ + 1)
              ≠ (b, c.delivered s b + 1) := by
            intro h
            exact hb (congrArg Prod.fst h).symm
          exact (hnm a₀ (c.delivered s a₀ + 1) b
            (c.delivered s b + 1) hk₀1 hk₀m (by omega) hkbm hne'
            (by omega)) (by omega)
        -- The two-step tail: hidden receipt, then hidden delivery.
        have hrecvEn : Enabled c
            (.receive s a₀ (c.delivered s a₀ + 1)) := ⟨hk₀1, hk₀m⟩
        have hobs₁ : (apply c
            (.receive s a₀ (c.delivered s a₀ + 1))).observed
            = c.observed := by
          funext b
          simp only [apply]
          by_cases hb : b = s
          · subst hb
            rw [if_pos rfl]
            funext x
            show max (c.observed b x)
              (c.dep a₀ (c.delivered b a₀ + 1) x) = c.observed b x
            have h1 : c.dep a₀ (c.delivered b a₀ + 1) x ≤ Q b x :=
              hdepQ x
            have h2 : Q b x ≤ c.observed b x := hbelow b hs x
            omega
          · rw [if_neg hb]
        have hwf₁ : WF (apply c
            (.receive s a₀ (c.delivered s a₀ + 1))) :=
          wf_apply hwf hrecvEn
        have hdelEn : Enabled (apply c
            (.receive s a₀ (c.delivered s a₀ + 1)))
            (.deliver s a₀ (c.delivered s a₀ + 1)) := by
          refine ⟨?_, rfl, ?_⟩
          · simp [apply]
          · intro b hb
            exact hcov b hb
        set c₂ : Config P := apply (apply c
          (.receive s a₀ (c.delivered s a₀ + 1)))
          (.deliver s a₀ (c.delivered s a₀ + 1)) with hc₂
        have hwf₂ : WF c₂ := wf_apply hwf₁ hdelEn
        have hnm₂ : NoMutualCitation c₂ :=
          noMutualCitation_apply hwf₁
            (noMutualCitation_apply hwf hnm hrecvEn) hdelEn
        have hdel₂ : ∀ t x, c₂.delivered t x
            = if t = s ∧ x = a₀ then c.delivered s a₀ + 1
              else c.delivered t x := by
          intro t x
          rw [hc₂]
          simp only [apply]
          by_cases hts : t = s
          · subst hts
            rw [if_pos rfl]
            show max (c.delivered t x)
              (c.dep a₀ (c.delivered t a₀ + 1) x) = _
            by_cases hxa : x = a₀
            · rw [if_pos ⟨rfl, hxa⟩, hxa]
              have hown := hwf.dep_own a₀ (c.delivered t a₀ + 1)
                hk₀1 hk₀m
              omega
            · rw [if_neg (fun h => hxa h.2)]
              have := hcov x hxa
              omega
          · rw [if_neg hts, if_neg (fun h => hts h.1)]
        have hobs₂ : c₂.observed = c.observed := hobs₁
        have hmint₂ : c₂.minted = c.minted := rfl
        have hdep₂ : c₂.dep = c.dep := rfl
        -- The deficit fell by one; recurse.
        have hdef₂ : deficit o Q c₂ ≤ n := by
          have hlt : deficit o Q c₂ < deficit o Q c := by
            refine Finset.sum_lt_sum (fun t _ => ?_)
              ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩, ?_⟩
            · refine Finset.sum_le_sum fun x _ => ?_
              rw [hdel₂ t x]
              by_cases hts : t = s ∧ x = a₀
              · rw [if_pos hts]
                obtain ⟨rfl, rfl⟩ := hts
                omega
              · rw [if_neg hts]
            · refine Finset.sum_lt_sum (fun x _ => ?_)
                ⟨a₀, Finset.mem_univ a₀, ?_⟩
              · rw [hdel₂ s x]
                by_cases hsx : s = s ∧ x = a₀
                · rw [if_pos hsx]
                  obtain ⟨_, rfl⟩ := hsx
                  omega
                · rw [if_neg hsx]
              · rw [hdel₂ s a₀, if_pos ⟨rfl, rfl⟩]
                omega
          omega
        have hbelow₂ : ∀ t, t ≠ o → Q t ≤ c₂.observed t := by
          intro t ht
          rw [hobs₂]
          exact hbelow t ht
        have hclosed₂ : ∀ t, t ≠ o → ∀ a k, 1 ≤ k → k ≤ Q t a →
            c₂.dep a k ≤ Q t := by
          intro t ht a k h1 h2
          rw [hdep₂]
          exact hclosed t ht a k h1 h2
        have hstart₂ : ∀ t, t ≠ o → c₂.delivered t ≤ Q t := by
          intro t ht x
          rw [hdel₂ t x]
          by_cases hts : t = s ∧ x = a₀
          · rw [if_pos hts]
            obtain ⟨rfl, rfl⟩ := hts
            exact hk₀Q
          · rw [if_neg hts]
            exact hstart t ht x
        obtain ⟨tail, hltail, hevtail, hobst, hdelo, hdels, hmt, hdt⟩
          := ih c₂ hwf₂ hnm₂ hdef₂ hbelow₂ hclosed₂ hstart₂
        refine ⟨.receive s a₀ (c.delivered s a₀ + 1)
          :: .deliver s a₀ (c.delivered s a₀ + 1) :: tail,
          ⟨hrecvEn, hdelEn, hltail⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show (view o c
            (.receive s a₀ (c.delivered s a₀ + 1))).toList ++
            ((view o (apply c (.receive s a₀ (c.delivered s a₀ + 1)))
              (.deliver s a₀ (c.delivered s a₀ + 1))).toList ++
              evidence o c₂ tail) = []
          have h1 : view o c (.receive s a₀ (c.delivered s a₀ + 1))
              = none := by
            show (if s = o then _ else none) = none
            rw [if_neg hs]
          have h2 : view o
              (apply c (.receive s a₀ (c.delivered s a₀ + 1)))
              (.deliver s a₀ (c.delivered s a₀ + 1)) = none := by
            show (if s = o then _ else none) = none
            rw [if_neg hs]
          rw [h1, h2, hevtail]
          rfl
        · show (runOn c₂ tail).observed = c.observed
          rw [hobst, hobs₂]
        · show (runOn c₂ tail).delivered o = c.delivered o
          rw [hdelo]
          funext x
          rw [hdel₂ o x, if_neg (fun h => hs h.1.symm)]
        · intro t ht
          exact hdels t ht
        · show (runOn c₂ tail).minted = c.minted
          rw [hmt, hmint₂]
        · show (runOn c₂ tail).dep = c.dep
          rw [hdt, hdep₂]

/-- Dominated just-in-time insertion: from any well-formed, acyclic
state whose hidden delivery rows sit at or below a testimony-closed,
receipt-dominated floor, a hidden tail raises every hidden row
exactly to the floor while fixing the evidence, the receipt plane,
the observer's delivery row, the authored counts, and the testimony
table. This is FPLS clause four as a theorem of the machine: the
receive door is the transport axiom. -/
theorem dominated_insertion {o : P} {Q : P → Cut P} {c : Config P}
    (hwf : WF c) (hnm : NoMutualCitation c)
    (hbelow : ∀ s, s ≠ o → Q s ≤ c.observed s)
    (hclosed : ∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a →
      c.dep a k ≤ Q s)
    (hstart : ∀ s, s ≠ o → c.delivered s ≤ Q s) :
    ∃ tail, Legal c tail ∧ evidence o c tail = [] ∧
      (runOn c tail).observed = c.observed ∧
      (runOn c tail).delivered o = c.delivered o ∧
      (∀ s, s ≠ o → (runOn c tail).delivered s = Q s) ∧
      (runOn c tail).minted = c.minted ∧
      (runOn c tail).dep = c.dep :=
  raise_floor_aux (deficit o Q c) c hwf hnm le_rfl hbelow hclosed
    hstart

end Insertion

/-! ## The bridge

The exchange theorem: over one witness run, the closed floors are
exactly the attainable delivery endpoints beside the witness's
receipt endpoint. Sufficiency composes thinning with insertion;
necessity is the S813 invariant read at the endpoint. -/

section Bridge

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Sufficiency: every closed floor over a fiber witness is attained
by a same-evidence run that preserves the witness's receipt
endpoint, authored counts, and testimony table. -/
theorem closedFloor_replay {o : P} {E : List (Atom P)}
    {tr : List (Act P)} (htr : tr ∈ Fib o E) {Q : P → Cut P}
    (hQ : ClosedFloor o E (runOn (init P) tr) Q) :
    ∃ tr' ∈ Fib o E,
      (runOn (init P) tr').observed = (runOn (init P) tr).observed ∧
      (runOn (init P) tr').delivered = Q ∧
      (runOn (init P) tr').minted = (runOn (init P) tr).minted ∧
      (runOn (init P) tr').dep = (runOn (init P) tr).dep := by
  obtain ⟨hleg, hev⟩ := htr
  -- Phase one: thin the witness onto the floor.
  have hrep : ∀ s v,
      Atom.report s Plane.delivery v ∈ evidence o (init P) tr →
        v ≤ Q s := by
    intro s v hv
    refine le_trans ?_ (hQ.seeded s)
    have hv' : Atom.report s Plane.delivery v ∈ E := hev ▸ hv
    exact le_foldJoin hv' (by simp)
  have hcl : ∀ s, s ≠ o → ∀ a k, 1 ≤ k → k ≤ Q s a →
      k ≤ (runOn (init P) tr).minted a →
      (runOn (init P) tr).dep a k ≤ Q s :=
    fun s _ a k h1 h2 _ => hQ.floor_closed s a k h1 h2
  obtain ⟨hleg', hinv, hev'⟩ := thin_run tr (init P) (init P)
    (wf_init (P := P)) (thinInv_init o Q) hleg hcl hrep
  have hwf₁' : WF (runOn (init P) (tr.filter (keepAct o Q))) :=
    wf_runOn (wf_init (P := P)) hleg'
  have hnm₁' : NoMutualCitation
      (runOn (init P) (tr.filter (keepAct o Q))) :=
    noMutualCitation_runOn (wf_init (P := P)) noMutualCitation_init
      hleg'
  -- Phase two: raise the thinned rows to the floor.
  obtain ⟨tail, hltail, hevtail, hobst, hdelo, hdels, hmt, hdt⟩ :=
    dominated_insertion (o := o) (Q := Q) hwf₁' hnm₁'
      (fun s _ => by
        rw [hinv.observed_eq]
        exact hQ.below_receipt s)
      (fun s _ a k h1 h2 => by
        rw [hinv.dep_eq]
        exact hQ.floor_closed s a k h1 h2)
      (fun s hso x => by
        rw [hinv.delivered_min s hso x]
        exact Nat.min_le_right _ _)
  refine ⟨tr.filter (keepAct o Q) ++ tail, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [legal_append]
    exact ⟨hleg', hltail⟩
  · rw [evidence_append, hev', hevtail, hev, List.append_nil]
  · rw [runOn_append, hobst, hinv.observed_eq]
  · rw [runOn_append]
    funext t
    by_cases ht : t = o
    · subst ht
      rw [hdelo, hinv.delivered_obs, hQ.observer_exact]
    · exact hdels t ht
  · rw [runOn_append, hmt, hinv.minted_eq]
  · rw [runOn_append, hdt, hinv.dep_eq]

/-- The exchange: the attainable endpoint pairs of a fiber are
exactly the pairs (witness receipt endpoint, closed floor over that
witness). The forward reading is `endpoint_closedFloor`; the
backward reading is the thinning-and-insertion replay. This is the
 semantic contract for the base machine: no premise beyond the
floor clauses survives. -/
theorem attainable_iff_closedFloor {o : P} {E : List (Atom P)}
    {U : P → Cut P} {Q : P → Cut P} :
    (∃ tr ∈ Fib o E, (runOn (init P) tr).observed = U ∧
      (runOn (init P) tr).delivered = Q)
    ↔ ∃ tr ∈ Fib o E, (runOn (init P) tr).observed = U ∧
        ClosedFloor o E (runOn (init P) tr) Q := by
  constructor
  · rintro ⟨tr, htr, hU, hQ⟩
    refine ⟨tr, htr, hU, ?_⟩
    rw [← hQ]
    exact endpoint_closedFloor htr
  · rintro ⟨tr, htr, hU, hQ⟩
    obtain ⟨tr', htr', hobs, hdel, _, _⟩ := closedFloor_replay htr hQ
    exact ⟨tr', htr', hobs.trans hU, hdel⟩

end Bridge

end TwoPlaneRealizability
end MinervaOrder

/-! ## Axiom footprint

The bridge layer admits no domain axioms beyond the mathlib
baseline. These guards make any footprint growth fail the build. -/

/-- info: 'MinervaOrder.TwoPlaneRealizability.runOn_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.runOn_append

/-- info: 'MinervaOrder.TwoPlaneRealizability.legal_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.legal_append

/-- info: 'MinervaOrder.TwoPlaneRealizability.evidence_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.evidence_append

/-- info: 'MinervaOrder.TwoPlaneRealizability.noMutualCitation_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.noMutualCitation_runOn

/-- info: 'MinervaOrder.TwoPlaneRealizability.endpoint_closedFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.endpoint_closedFloor

/-- info: 'MinervaOrder.TwoPlaneRealizability.dominated_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.dominated_insertion

/-- info: 'MinervaOrder.TwoPlaneRealizability.closedFloor_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.closedFloor_replay

/-- info: 'MinervaOrder.TwoPlaneRealizability.attainable_iff_closedFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.attainable_iff_closedFloor

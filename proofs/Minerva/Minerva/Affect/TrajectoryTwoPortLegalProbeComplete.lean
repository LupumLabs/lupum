import Minerva.Affect.TrajectoryTwoPortLegalProbe

/-!
# Owner-coded legal probes over arbitrary captures: completeness

This module proves the converse of `legalProbe_of_source` of
`Minerva.Affect.TrajectoryTwoPortLegalProbe` and states the two characterizations
(report lines 665-700) as distinct theorems.

* `build`: the source of the completeness proof (report lines 352-364). Its root table reads the
  LP4 head at a normal base of each root view; each follow-up reads the LP4 tail at a normal
  base with that delivered datum (`planFrom`, `planFrom_spec`). `legalProbe_complete` uses only
  LP2, LP4, LP5 and normal completion; Lemma 4 of the report is not used (audit F2).
* `legalProbe_iff`: under H-comp, H-code
  and H-ord, a family meets LP1 to LP5 if and only if one source realizes it on each legal
  table of each valuation. The source makes at most two entries. `legalProbe_core_iff`: LP2,
  LP4 and LP5 alone (audit F1).
* TP-view: declared references per root view, possibly at other
  valuations (`RefsBase`); legal marker and order rows at the references only (`RefsStar`);
  first-view coverage in place of completion (`Coverage`); `ViewProbe` (TP1 to TP4 at the
  references and TP5-view). `viewCovered_iff` (`view_covered_probe_iff_source`).
* `lp4_of_lp2_lp5_view` (intake deduction ND1): TP5-view at the star rows of the references
  gives TP4. The proof needs no premise that the datum determines the response.
  `viewCovered_core_iff`: TP2 and TP5-view alone characterize the image.
* Corollaries. `uniform_of_legalProbe`: two legal tables with one root view and one datum at
  each coordinate are cut along one schedule, also across valuations. `shield_of_legalProbe`
  (Shielded Transport, P34): two legal tables that differ at one coordinate with one datum
  there. `baseline_iff`: on the product domain with a normal body at each coordinate the
  hypotheses hold (the independent baseline).
* Pins on the interface `ιp`: use and dispose, the policy `strands`, a hidden bit in the payload,
  and the store markers (a pre-commit refusal with the empty word, a fault after a write that
  strands the whole capture). `marker_obligation` (register Q168): the theorem holds, and a
  marker row keeps the word and the stranded set of the marker. `comp_needed` (report lines
  399-405): without H-comp a constant fault meets LP1 to LP5 and has no source. `lp4_needed`:
  a family that reads the hidden bit meets LP1, LP2, LP3 and LP5, fails LP4 and has no source.
  `recolour_rejected`: a family that recolours the stranded set of each fault has the same
  tags and fails LP5.
* `corner_agrees`: on the corner interface `ιc` (the valuations of the capture model, requests
  `Op`, the reply as the datum) the evaluator of this slice gives the corner exit of `evalν`
  for each of the 25 control shapes.
* Coverage as the provider obligation. `coverage_of_hcomp`: normal
  completion gives `Coverage` for the selection `rootRows` of all normal bases at each root view;
  `refsBase_allBases` and `viewCovered_iff_of_hcomp` apply `viewCovered_iff` there.
  `coverage_needed`: on the product domain of `ιp` (which has normal completion, `hcomp_Iu`), one
  reference `s₀`, the hole row `Φh` with a reply at `i` that `s₀` does not carry, and the hole
  family `chole` meet `RefsBase`, `RefsStar` and `ViewProbe` without `Coverage`, and no source
  realizes `chole`. So `Coverage` cannot be dropped from `viewCovered_iff`.

Non-claims. No composition (N4), no renewed owners (R1), no completion-free relation CF in
general, no judgment on `Cmd`, no Rust. The leaf imports only the model leaf, so the corner
predicate `LegalProbe` of N1 and N1b is not compared here. TP-view is not claimed necessary,
and it is not claimed for three or more entries.
-/

namespace Minerva.Affect.TrajectoryTwoPortLegalProbeComplete

open Minerva.Affect.OwnedOnce
open Minerva.Affect.Trajectory
open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortCapture
open Minerva.Affect.TrajectoryTwoPortLegalProbe

variable {L : Type} [DecidableEq L] {ι : Iface L} (M : Marks ι)

/-! ## The constructed source -/

/-- A plan from a schedule head and a follow-up table. -/
def extendPlan (f : (x : Ident) → ι.Req x → ι.D → Option (ι.Req x.other)) :
    Sched ι → Plan ι
  | .stop => .ret
  | .one x q _ => .req x q (f x q)

/-- The decoded follow-up at root view `z`, head `x.q` and datum `d`, read at some witness row
`w` of a set `W`; `none` when no witness has that datum. -/
noncomputable def tailFrom (W : Set (Σ μ : ι.V, Table ι μ)) (c : Family ι) (x : Ident)
    (q : ι.Req x) (d : ι.D) : Option (ι.Req x.other) :=
  open Classical in
  if h : ∃ w : (Σ μ : ι.V, Table ι μ) × Option (ι.Req x.other),
      w.1 ∈ W ∧ Dec M c w.1.1 w.1.2 (.one x q w.2) ∧ datOf ι (w.1.2 x q) = some d
  then (Classical.choose h).2 else none

/-- The plan decoded at some witness row of `W`, with follow-ups from `tailFrom`. -/
noncomputable def planFrom (W : Set (Σ μ : ι.V, Table ι μ)) (c : Family ι) : Plan ι :=
  open Classical in
  if h : ∃ w : (Σ μ : ι.V, Table ι μ) × Sched ι, w.1 ∈ W ∧ Dec M c w.1.1 w.1.2 w.2
  then extendPlan (tailFrom M W c) (Classical.choose h).2 else .ret

/-- The witness rows of a root view: the normal bases of the valuations with that view. -/
def rootRows (I : (ν : ι.V) → Set (Table ι ν)) (z : ι.Z) : Set (Σ μ : ι.V, Table ι μ) :=
  {w | ι.root w.1 = z ∧ w.2 ∈ Base I w.1}

/-- The finite source of the completeness proof (report lines 352-364): the root table reads the
LP4 head, and each follow-up reads the LP4 tail. -/
noncomputable def build (I : (ν : ι.V) → Set (Table ι ν)) (c : Family ι) : Source ι :=
  fun z => planFrom M (rootRows I z) c

/-- The core of both completeness proofs. Let `W` be a set of witness rows on which the view
equations hold. If `Φ` has a witness row decoding to `L`, and a witness row with the datum of
`Φ` at the head of `L` whenever that datum exists, then the cut of `Φ` along the decoded
schedule of that row is the answer of `planFrom W c` at `Φ`. -/
theorem planFrom_spec (W : Set (Σ μ : ι.V, Table ι μ)) {c : Family ι}
    (hv : ∀ b b' L L', b ∈ W → b' ∈ W → Dec M c b.1 b.2 L → Dec M c b'.1 b'.2 L' →
      ViewEq b.2 b'.2 L L')
    {ν : ι.V} (Φ : Table ι ν) {b : Σ μ : ι.V, Table ι μ} {L : Sched ι} (hb : b ∈ W)
    (hL : Dec M c b.1 b.2 L) :
    (L = .stop → exec ι ν Φ (planFrom M W c) = assemble ι ν L Φ) ∧
      ∀ x q k, L = .one x q k → ∃ g, planFrom M W c = .req x q g ∧
        (∀ b' k' d, b' ∈ W → Dec M c b'.1 b'.2 (.one x q k') → datOf ι (b'.2 x q) = some d →
          g d = k') := by
  have hex : ∃ w : (Σ μ : ι.V, Table ι μ) × Sched ι, w.1 ∈ W ∧ Dec M c w.1.1 w.1.2 w.2 :=
    ⟨(b, L), hb, hL⟩
  obtain ⟨hw, hdw⟩ := Classical.choose_spec hex
  have hvw := hv _ _ _ _ hw hb hdw hL
  have hplan : planFrom M W c = extendPlan (tailFrom M W c) (Classical.choose hex).2 := by
    simp only [planFrom, dif_pos hex]
  refine ⟨fun hs => ?_, fun x q k hk => ?_⟩
  · subst hs
    rw [hplan]
    generalize hw2 : (Classical.choose hex).2 = w2 at hvw
    cases w2 with
    | stop => rfl
    | one => exact absurd hvw.1 nofun
  · subst hk
    generalize hw2 : (Classical.choose hex).2 = w2 at hvw hplan
    cases w2 with
    | stop => exact absurd hvw.1 nofun
    | one x' q' k₀ =>
      have hh := hvw.1
      simp only [Sched.head, Option.some.injEq, Sigma.mk.injEq] at hh
      obtain ⟨hx, hq⟩ := hh
      subst x'
      have hq' := eq_of_heq hq
      subst q'
      refine ⟨tailFrom M W c x q, hplan, fun b' k' d hb' hd' hdat => ?_⟩
      have hex' : ∃ w : (Σ μ : ι.V, Table ι μ) × Option (ι.Req x.other),
          w.1 ∈ W ∧ Dec M c w.1.1 w.1.2 (.one x q w.2) ∧ datOf ι (w.1.2 x q) = some d :=
        ⟨(b', k'), hb', hd', hdat⟩
      obtain ⟨hw', hdw', hdatw'⟩ := Classical.choose_spec hex'
      simp only [tailFrom, dif_pos hex']
      exact (hv _ _ _ _ hw' hb' hdw' hd').2 x q _ _ rfl rfl (hdatw'.trans hdat.symm)

variable {I : (ν : ι.V) → Set (Table ι ν)}

/-- Completeness (report lines 352-372; lines 257-261) from LP2, LP4 and LP5 under normal
completion. Lemma 4 of the report is not used: LP5 holds at every completion (audit F2). -/
theorem legalProbe_complete (hcomp : HComp I) {c : Family ι}
    (h2 : ∀ ν s, s ∈ Base I ν → ∃ L, Dec M c ν s L)
    (h4 : ∀ ν μ s t L L', s ∈ Base I ν → t ∈ Base I μ → ι.root ν = ι.root μ →
      Dec M c ν s L → Dec M c μ t L' → ViewEq s t L L')
    (h5 : ∀ ν Φ s L, Φ ∈ I ν → Completes I ν Φ s → Dec M c ν s L →
      c ν Φ = assemble ι ν L Φ) :
    ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι (build M I c) ν Φ := by
  intro ν Φ hΦ
  obtain ⟨s, hs⟩ := hcomp ν Φ hΦ
  obtain ⟨L, hL⟩ := h2 ν s hs.1
  rw [h5 ν Φ s L hΦ hs hL]
  have hv : ∀ b b' L L', b ∈ rootRows I (ι.root ν) → b' ∈ rootRows I (ι.root ν) →
      Dec M c b.1 b.2 L → Dec M c b'.1 b'.2 L' → ViewEq b.2 b'.2 L L' :=
    fun b b' L L' hb hb' hd hd' => h4 _ _ _ _ _ _ hb.2 hb'.2 (hb.1.trans hb'.1.symm) hd hd'
  have hb : (⟨ν, s⟩ : Σ μ : ι.V, Table ι μ) ∈ rootRows I (ι.root ν) := ⟨rfl, hs.1⟩
  obtain ⟨hstop, hone⟩ := planFrom_spec M _ hv Φ hb hL
  show _ = exec ι ν Φ (planFrom M (rootRows I (ι.root ν)) c)
  cases L with
  | stop => exact (hstop rfl).symm
  | one x q k =>
    obtain ⟨g, hg, hgk⟩ := hone x q k rfl
    rw [hg]
    refine exec_req_congr ι ν Φ x q _ _ fun d hd => ?_
    refine (hgk ⟨ν, s⟩ k d hb hL ?_).symm
    show datOf ι (s x q) = some d
    rw [hs.2 x q (kindOf_of_datOf ι hd)]
    exact hd

/-- Theorem 1 and Theorem TP (`terminal_probe_iff_source` lines 678-681).
Under normal completion, legal marker rows and legal order rows, a family meets LP1 to LP5 if
and only if one source realizes it on every legal table of every valuation. The source makes at
most two entries on each execution, uniformly (by the type of `Plan`). There is no finiteness
hypothesis on the family. -/
theorem legalProbe_iff (hcomp : HComp I) (hcode : HCode M I) (hord : HOrd M I)
    (c : Family ι) :
    LegalProbe M I c ↔ ∃ t : Source ι, ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ :=
  ⟨fun h => ⟨build M I c, legalProbe_complete M hcomp h.lp2 h.lp4 h.lp5⟩,
    fun ⟨t, ht⟩ => legalProbe_of_source M hcode hord t ht⟩

/-- LP1 and LP3 are derivable (audit F1): LP2, LP4 and LP5 alone characterize the image. -/
theorem legalProbe_core_iff (hcomp : HComp I) (hcode : HCode M I) (hord : HOrd M I)
    (c : Family ι) :
    ((∀ ν s, s ∈ Base I ν → ∃ L, Dec M c ν s L) ∧
      (∀ ν μ s t L L', s ∈ Base I ν → t ∈ Base I μ → ι.root ν = ι.root μ →
        Dec M c ν s L → Dec M c μ t L' → ViewEq s t L L') ∧
      (∀ ν Φ s L, Φ ∈ I ν → Completes I ν Φ s → Dec M c ν s L →
        c ν Φ = assemble ι ν L Φ)) ↔
      ∃ t : Source ι, ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ :=
  ⟨fun ⟨h2, h4, h5⟩ => ⟨build M I c, legalProbe_complete M hcomp h2 h4 h5⟩,
    fun h => let h' := (legalProbe_iff M hcomp hcode hord c).mpr h; ⟨h'.lp2, h'.lp4, h'.lp5⟩⟩

/-! ## First-view coverage -/

variable (I) (B : ι.Z → Set (Σ μ : ι.V, Table ι μ))

/-- The declared references: each reference of root view `z` is a normal base at a valuation
with root view `z`. References may lie at other valuations. -/
def RefsBase : Prop := ∀ z b, b ∈ B z → ι.root b.1 = z ∧ b.2 ∈ Base I b.1

/-- The marker rows and the order row of each reference are legal. -/
def RefsStar : Prop :=
  ∀ z b, b ∈ B z → (∀ x k, mark M x k b.2 ∈ I b.1) ∧ orderRow M b.1 ∈ I b.1

/-- First-view coverage (report lines 402-408): each legal root view has a reference, and each
normal datum of a legal table at each coordinate is the datum of a reference there. -/
def Coverage : Prop :=
  ∀ ν Φ, Φ ∈ I ν → (B (ι.root ν)).Nonempty ∧
    ∀ x q d, datOf ι (Φ x q) = some d → ∃ b ∈ B (ι.root ν), datOf ι (b.2 x q) = some d

/-- TP1 to TP4 at the references and TP5-view (report lines 410-418). TP5-view compares the cut
at the schedule of a reference when the schedule is empty, when the actual head is abnormal,
or when the actual head is normal with the datum of the reference. -/
structure ViewProbe (c : Family ι) : Prop where
  tp1 : ∀ z b, b ∈ B z → kindOf (c b.1 b.2) = .normal
  tp2 : ∀ z b, b ∈ B z → ∃ L, Dec M c b.1 b.2 L
  tp3 : ∀ z b L, b ∈ B z → Dec M c b.1 b.2 L → c b.1 b.2 = assemble ι b.1 L b.2
  tp4 : ∀ z b b' L L', b ∈ B z → b' ∈ B z → Dec M c b.1 b.2 L → Dec M c b'.1 b'.2 L' →
    ViewEq b.2 b'.2 L L'
  tp5 : ∀ ν Φ b L, Φ ∈ I ν → b ∈ B (ι.root ν) → Dec M c b.1 b.2 L →
    HeadAgree ι Φ b.2 L.plan → c ν Φ = assemble ι ν L Φ

variable {I B}

/-- Agreement at the head of a run is agreement at the head of its plan. -/
theorem headAgree_runOf {ν μ μ' : ι.V} (Φ : Table ι ν) (s : Table ι μ) (s' : Table ι μ')
    (p : Plan ι) : HeadAgree ι Φ s (runOf ι p s').plan ↔ HeadAgree ι Φ s p := by
  cases p <;> exact Iff.rfl

/-- Soundness of TP-view. Coverage is not used. -/
theorem viewProbe_of_source (hbase : RefsBase I B) (hstar : RefsStar M I B) (t : Source ι)
    {c : Family ι} (hc : ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ) : ViewProbe M I B c := by
  have hd : ∀ z b, b ∈ B z → Dec M c b.1 b.2 (runOf ι (t z) b.2) := fun z b hb => by
    have h := dec_of_source M t hc (hbase z b hb).2 (hstar z b hb).1 (hstar z b hb).2
    rwa [(hbase z b hb).1] at h
  refine ⟨fun z b hb => ?_, fun z b hb => ⟨_, hd z b hb⟩, fun z b L hb hL => ?_,
    fun z b b' L L' hb hb' hL hL' => ?_, fun ν Φ b L hΦ hb hL ha => ?_⟩
  · rw [hc _ _ (hbase z b hb).2.1]
    exact kindOf_exec_of_normal ι _ _ (hbase z b hb).2.2 _
  · rw [dec_unique M hL (hd z b hb), hc _ _ (hbase z b hb).2.1, interpret, (hbase z b hb).1]
    exact exec_eq_assemble ι _ _ _ (headAgree_refl ι _ _)
  · rw [dec_unique M hL (hd z b hb), dec_unique M hL' (hd z b' hb')]
    exact viewEq_runOf _ _ _
  · rw [dec_unique M hL (hd _ b hb)] at ha ⊢
    rw [hc ν Φ hΦ, interpret]
    exact exec_eq_assemble ι _ _ _ ((headAgree_runOf Φ b.2 b.2 _).mp ha)

/-- Completeness of TP-view (report line 425): TP2, TP4 and TP5-view with first-view coverage.
The references need not be normal bases here. -/
theorem viewProbe_complete (hcov : Coverage I B) {c : Family ι}
    (h2 : ∀ z b, b ∈ B z → ∃ L, Dec M c b.1 b.2 L)
    (h4 : ∀ z b b' L L', b ∈ B z → b' ∈ B z → Dec M c b.1 b.2 L → Dec M c b'.1 b'.2 L' →
      ViewEq b.2 b'.2 L L')
    (h5 : ∀ ν Φ b L, Φ ∈ I ν → b ∈ B (ι.root ν) → Dec M c b.1 b.2 L →
      HeadAgree ι Φ b.2 L.plan → c ν Φ = assemble ι ν L Φ) :
    ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι (fun z => planFrom M (B z) c) ν Φ := by
  intro ν Φ hΦ
  obtain ⟨⟨b₀, hb₀⟩, hcov'⟩ := hcov ν Φ hΦ
  obtain ⟨L₀, hL₀⟩ := h2 _ b₀ hb₀
  have hv := h4 (ι.root ν)
  obtain ⟨hstop, hone⟩ := planFrom_spec M _ hv Φ hb₀ hL₀
  show _ = exec ι ν Φ (planFrom M (B (ι.root ν)) c)
  cases L₀ with
  | stop => rw [h5 ν Φ b₀ _ hΦ hb₀ hL₀ trivial]; exact (hstop rfl).symm
  | one x q k₀ =>
    obtain ⟨g, hg, hgk⟩ := hone x q k₀ rfl
    rw [hg]
    cases hdΦ : datOf ι (Φ x q) with
    | none =>
      rw [h5 ν Φ b₀ _ hΦ hb₀ hL₀ (fun d hd => absurd (hdΦ.symm.trans hd) nofun)]
      exact exec_req_congr ι ν Φ x q _ _ fun d hd => absurd (hdΦ.symm.trans hd) nofun
    | some d =>
      obtain ⟨b₁, hb₁, hd₁⟩ := hcov' x q d hdΦ
      obtain ⟨L₁, hL₁⟩ := h2 _ b₁ hb₁
      have hh := (hv _ _ _ _ hb₀ hb₁ hL₀ hL₁).1
      cases L₁ with
      | stop => exact absurd hh nofun
      | one x' q' k₁ =>
        simp only [Sched.head, Option.some.injEq, Sigma.mk.injEq] at hh
        obtain ⟨hx, hq⟩ := hh
        subst x'
        have hq' := eq_of_heq hq
        subst q'
        rw [h5 ν Φ b₁ _ hΦ hb₁ hL₁ (fun d' hd' => by
          rw [hdΦ] at hd'
          cases hd'
          exact hd₁)]
        refine exec_req_congr ι ν Φ x q _ _ fun d' hd' => ?_
        rw [hdΦ] at hd'
        cases hd'
        exact (hgk b₁ k₁ d hb₁ hL₁ hd₁).symm

/-- Theorem TP-view (`view_covered_probe_iff_source` lines 683-687), a theorem
distinct from `legalProbe_iff`. First-view coverage replaces normal completion; marker rows
and order rows are required only at the declared references. -/
theorem viewCovered_iff (hbase : RefsBase I B) (hstar : RefsStar M I B) (hcov : Coverage I B)
    (c : Family ι) :
    ViewProbe M I B c ↔ ∃ t : Source ι, ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ :=
  ⟨fun h => ⟨_, viewProbe_complete M hcov h.tp2 h.tp4 h.tp5⟩,
    fun ⟨t, ht⟩ => viewProbe_of_source M hbase hstar t ht⟩

/-! ## TP4 from TP2 and TP5-view (intake deduction ND1) -/

theorem datOf_eq_none {ν : ι.V} {x : Ident} {q : ι.Req x} {b : Body ι ν x q}
    (h : kindOf b ≠ .normal) : datOf ι b = none := by
  cases hd : datOf ι b with
  | none => rfl
  | some d => exact absurd (kindOf_of_datOf ι hd) h

/-- A decoded schedule has head `x.q` when the code of `x` reads `q` and the order row shows the
order symbol of `x`. -/
theorem head_of_used {c : Family ι} {ν : ι.V} {t : Table ι ν} {L' : Sched ι} {x : Ident}
    {q : ι.Req x} (hL' : Dec M c ν t L') (hu : UsedAt M c ν t x (some q))
    (ho : kindOf (c ν (orderRow M ν)) = M.kind (M.ord x)) : L'.head = some ⟨x, q⟩ := by
  cases L' with
  | stop =>
    cases x
    · exact absurd (usedAt_unique M hL'.1 hu) nofun
    · exact absurd (usedAt_unique M hL'.2 hu) nofun
  | one y q' k' =>
    cases x <;> cases y
    · cases usedAt_unique M hL'.1 hu
      rfl
    · have e := usedAt_unique M hL'.2.1 hu
      exact absurd (M.kind_inj (ho.symm.trans (hL'.2.2 q e))) M.ord_ne
    · have e := usedAt_unique M hL'.2.1 hu
      exact absurd (M.kind_inj ((hL'.2.2 q e).symm.trans ho)) M.ord_ne
    · cases usedAt_unique M hL'.1 hu
      rfl

/-- Intake deduction ND1: under TP-view, TP4 follows from TP2
and TP5-view. TP5-view at the marker rows and the order row of one reference, read with the
schedule of another reference, fixes the head; at the marker rows of the other owner, with an
equal datum at the head, it fixes the follow-up. The proof needs no hypothesis that the datum
determines the response. -/
theorem lp4_of_lp2_lp5_view (hbase : RefsBase I B) (hstar : RefsStar M I B) {c : Family ι}
    (h5 : ∀ ν Φ b L, Φ ∈ I ν → b ∈ B (ι.root ν) → Dec M c b.1 b.2 L →
      HeadAgree ι Φ b.2 L.plan → c ν Φ = assemble ι ν L Φ) :
    ∀ z b b' L L', b ∈ B z → b' ∈ B z → Dec M c b.1 b.2 L → Dec M c b'.1 b'.2 L' →
      ViewEq b.2 b'.2 L L' := by
  intro z b b' L L' hb hb' hL hL'
  obtain ⟨hr', hbase'⟩ := hbase z b' hb'
  obtain ⟨hm', ho'⟩ := hstar z b' hb'
  have hbz : b ∈ B (ι.root b'.1) := hr' ▸ hb
  have key : ∀ Φ, Φ ∈ I b'.1 → HeadAgree ι Φ b.2 L.plan → c b'.1 Φ = assemble ι b'.1 L Φ :=
    fun Φ hΦ ha => h5 _ Φ b L hΦ hbz hL ha
  have habn : ∀ x q a, kindOf (M.body b'.1 x q a) ≠ .normal := fun x q a => by
    rw [M.body_kind]
    exact M.kind_abn a
  cases L with
  | stop =>
    have hd : Dec M c b'.1 b'.2 .stop := by
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> rw [key _ (hm' _ k) trivial] <;> rfl
    exact dec_unique M hd hL' ▸ ⟨rfl, fun _ _ _ _ h => nomatch h⟩
  | one x q k =>
    have hm : ∀ k₁, mark M x k₁ b'.2 x q = M.body b'.1 x q (M.code x q k₁) := fun k₁ =>
      mark_self M x k₁ b'.2 q
    have hu : UsedAt M c b'.1 b'.2 x (some q) := fun k₁ => by
      rw [key _ (hm' x k₁) (fun d hd => by rw [hm, datOf_eq_none (habn _ _ _)] at hd; cases hd),
        assemble, Sched.plan, kindOf_exec_abn _ _ _ _ _ _ (by rw [hm]; exact habn _ _ _), hm,
        M.body_kind]
    have hoo : kindOf (c b'.1 (orderRow M b'.1)) = M.kind (M.ord x) := by
      rw [key _ ho' (fun d hd => by
          simp only [orderRow, datOf_eq_none (habn _ _ _)] at hd
          cases hd),
        assemble, Sched.plan, kindOf_exec_abn _ _ _ _ _ _ (habn _ _ _), orderRow, M.body_kind]
    refine ⟨(head_of_used M hL' hu hoo).symm ▸ rfl, fun x₀ q₀ k₀ k₀' h h' hd => ?_⟩
    simp only [Sched.one.injEq] at h
    obtain ⟨hx, hq, hk⟩ := h
    subst x₀
    have hq' := eq_of_heq hq
    subst q₀
    have hk' := eq_of_heq hk
    subst k₀
    have hn := hbase'.2 x q
    generalize ht : b'.2 x q = bt at hn
    cases bt with
    | normal K τ y =>
      have hother : ∀ k₁, mark M x.other k₁ b'.2 x q = .normal K τ y := fun k₁ => by
        rw [mark_other, ht]
      have hk₁ : UsedAt M c b'.1 b'.2 x.other k := by
        have hag : ∀ k₁, HeadAgree ι (mark M x.other k₁ b'.2) b.2 (Sched.plan ι (.one x q k)) :=
          fun k₁ d hd' => by rw [mark_other] at hd'; rw [hd]; exact hd'
        cases k with
        | none =>
          intro k₁
          rw [key _ (hm' _ k₁) (hag k₁), assemble, Sched.plan,
            kindOf_exec_normal ι _ _ x q _ τ y (hother k₁)]
        | some q' =>
          intro k₁
          rw [key _ (hm' _ k₁) (hag k₁), assemble, Sched.plan,
            kindOf_exec_normal ι _ _ x q _ τ y (hother k₁)]
          show kindOf (mark M x.other k₁ b'.2 x.other q') = _
          rw [mark_self, M.body_kind]
      have hdec : Dec M c b'.1 b'.2 (.one x q k) := ⟨hu, hk₁, fun q' _ => hoo⟩
      rw [h'] at hL'
      have e := dec_unique M hdec hL'
      simp only [Sched.one.injEq, heq_eq_eq, true_and] at e
      exact e
    | _ => cases hn

/-- TP-view with TP4 derived: TP2 and TP5-view alone characterize the image under first-view
coverage; TP1 and TP3 are the instance `Φ = s` of TP5-view. -/
theorem viewCovered_core_iff (hbase : RefsBase I B) (hstar : RefsStar M I B)
    (hcov : Coverage I B) (c : Family ι) :
    ((∀ z b, b ∈ B z → ∃ L, Dec M c b.1 b.2 L) ∧
      (∀ ν Φ b L, Φ ∈ I ν → b ∈ B (ι.root ν) → Dec M c b.1 b.2 L →
        HeadAgree ι Φ b.2 L.plan → c ν Φ = assemble ι ν L Φ)) ↔
      ∃ t : Source ι, ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ :=
  ⟨fun ⟨h2, h5⟩ => ⟨_, viewProbe_complete M hcov h2 (lp4_of_lp2_lp5_view M hbase hstar h5) h5⟩,
    fun h => let h' := (viewCovered_iff M hbase hstar hcov c).mpr h; ⟨h'.tp2, h'.tp5⟩⟩

/-! ## Corollaries -/

/-- Uniformity across valuations (the cross-valuation equation): two legal tables with one root
view and one delivered datum at each coordinate are cut along one schedule. -/
theorem uniform_of_legalProbe (hcomp : HComp I) (hcode : HCode M I) (hord : HOrd M I)
    {c : Family ι} (h : LegalProbe M I c) {ν μ : ι.V} {Φ : Table ι ν} {Ψ : Table ι μ}
    (hΦ : Φ ∈ I ν) (hΨ : Ψ ∈ I μ) (hr : ι.root ν = ι.root μ)
    (hd : ∀ x q, datOf ι (Φ x q) = datOf ι (Ψ x q)) :
    ∃ L, c ν Φ = assemble ι ν L Φ ∧ c μ Ψ = assemble ι μ L Ψ := by
  obtain ⟨t, ht⟩ := (legalProbe_iff M hcomp hcode hord c).mp h
  refine ⟨runOf ι (t (ι.root ν)) Φ, ?_, ?_⟩
  · rw [ht ν Φ hΦ, interpret]
    exact exec_eq_assemble ι _ _ _ (headAgree_refl ι _ _)
  · rw [ht μ Ψ hΨ, interpret, ← hr]
    refine exec_eq_assemble ι _ _ _ ?_
    cases t (ι.root ν) with
    | ret => trivial
    | req x q _ => exact fun d h' => (hd x q).trans h'

/-- Shielded Transport (register P34): two legal tables that differ at most at one coordinate,
with one delivered datum there (normal with the same datum, or abnormal in both), are cut
along one schedule. The output changes only by the relayed factor at that coordinate. -/
theorem shield_of_legalProbe (hcomp : HComp I) (hcode : HCode M I) (hord : HOrd M I)
    {c : Family ι} (h : LegalProbe M I c) {ν : ι.V} {Φ Ψ : Table ι ν} (hΦ : Φ ∈ I ν)
    (hΨ : Ψ ∈ I ν) (x : Ident) (q : ι.Req x)
    (hrest : ∀ y q', (⟨y, q'⟩ : Σ y, ι.Req y) ≠ ⟨x, q⟩ → Φ y q' = Ψ y q')
    (hd : datOf ι (Φ x q) = datOf ι (Ψ x q)) :
    ∃ L, c ν Φ = assemble ι ν L Φ ∧ c ν Ψ = assemble ι ν L Ψ := by
  refine uniform_of_legalProbe M hcomp hcode hord h hΦ hΨ rfl fun y q' => ?_
  by_cases he : (⟨y, q'⟩ : Σ y, ι.Req y) = ⟨x, q⟩
  · simp only [Sigma.mk.injEq] at he
    obtain ⟨rfl, hq⟩ := he
    cases eq_of_heq hq
    exact hd
  · rw [hrest y q' he]

/-- The independent baseline (report line 139): on the product domain, with a normal body at
each coordinate, normal completion, the marker rows and the order row hold, and LP1 to LP5
select the source families. The instance with requests `Op` and a datum without observation
is the corner over captures. -/
theorem baseline_iff (hnorm : ∀ ν x q, ∃ b : Body ι ν x q, kindOf b = .normal)
    (c : Family ι) :
    LegalProbe M (fun _ => Set.univ) c ↔ ∃ t : Source ι, ∀ ν Φ, c ν Φ = interpret ι t ν Φ := by
  have hcomp : HComp (fun ν => (Set.univ : Set (Table ι ν))) := by
    intro ν Φ _
    classical
    refine ⟨fun x q => if kindOf (Φ x q) = .normal then Φ x q else
      Classical.choose (hnorm ν x q), ⟨trivial, fun x q => ?_⟩, fun x q h' => if_pos h'⟩
    show kindOf (if kindOf (Φ x q) = .normal then Φ x q else Classical.choose (hnorm ν x q)) = _
    split
    · assumption
    · exact Classical.choose_spec (hnorm ν x q)
  rw [legalProbe_iff M hcomp (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial)]
  simp only [Set.mem_univ, true_implies]

/-! ## A concrete interface for the pins -/

/-- The label of an owner. -/
def labOf : Ident → Bool
  | .i => false
  | .j => true

/-- The pin valuation: each owner disposes one label and returns no bundle. -/
def vp : Val Bool where
  A _ := ∅
  B x := {labOf x}
  split _ := Finset.disjoint_empty_left _
  apart := by decide

/-- The pin interface: use and dispose, the shipped stranding policy, one valuation, one request
per owner, a payload with a reply and a hidden bit, and the reply as the datum. -/
def ιp : Iface Bool where
  S := ud
  P := strands
  hP := strands_frameStable
  V := Unit
  cap _ := vp
  Z := Unit
  root _ := ()
  Req _ := Unit
  Pay _ _ _ K := PLift (K = ∅) × Bool × Bool
  D := Bool
  dat y := y.2.1

/-- The normal body with reply `b` and hidden bit `h`: dispose the label. -/
def nb (x : Ident) (b h : Bool) : Body ιp () x () :=
  .normal ∅ ⟨[.dispose (labOf x)], by cases x <;> decide⟩ ⟨⟨rfl⟩, b, h⟩

/-- The marker bodies of the store: a pre-commit refusal with the empty word, and
a fault after a write that strands the whole capture. -/
def mb (x : Ident) : Bool → Body ιp () x ()
  | false => .refuse (vp.K x) (Path.nil _)
  | true => .fault (vp.K x) (vp.K x) (Finset.Subset.refl _)
      ⟨[.use (labOf x)], by cases x <;> decide⟩

/-- The pin symbols: `false` is refusal, `true` is fault. The code column is the fault; the
order pair is refusal for `i` and fault for `j`. -/
def Mp : Marks ιp where
  Sym := Bool
  kind a := if a then .fault else .refuse
  kind_inj := by decide
  kind_abn := by decide
  r _ := 1
  r_pos _ := Nat.one_pos
  code _ _ _ := true
  code_inj _ _ _ _ := rfl
  ord x := labOf x
  ord_ne := by decide
  body _ x _ a := mb x a
  body_kind _ _ _ a := by cases a <;> rfl

/-- The product domain of the pin interface. -/
def Iu : (ν : ιp.V) → Set (Table ιp ν) := fun _ => Set.univ

/-- Each coordinate of the pin interface has a normal body. -/
theorem hnorm_p : ∀ (ν : Unit) x (q : Unit), ∃ b : Body ιp ν x q, kindOf b = .normal :=
  fun _ x _ => ⟨nb x true false, rfl⟩

/-- The marker-body obligation (register Q168). The fault marker has a nonempty word and strands
the whole capture; the theorem holds on the pin domain; and at a marker row the answer of each
source with head `x` keeps the word and the stranded set of the marker literally. -/
theorem marker_obligation :
    (∀ x, (mb x true).path ≠ [] ∧ (mb x true).stranded = vp.K x) ∧
      (∀ c : Family ιp, LegalProbe Mp Iu c ↔
        ∃ t : Source ιp, ∀ ν Φ, c ν Φ = interpret ιp t ν Φ) ∧
      ∀ (t : Source ιp) x g (k : Fin 1) (s : Table ιp ()), t () = .req x () g →
        (interpret ιp t () (mark Mp x k s)).path = [.use (labOf x)] ∧
          (interpret ιp t () (mark Mp x k s)).stranded = vp.K x := by
  refine ⟨fun x => ⟨by cases x <;> decide, rfl⟩, baseline_iff Mp hnorm_p,
    fun t x g k s ht => ?_⟩
  have habn : kindOf (mark Mp x k s x ()) ≠ .normal := by
    rw [mark_self, Mp.body_kind]
    exact Mp.kind_abn _
  have he : interpret ιp t () (mark Mp x k s) =
      assemble ιp () (.one x () none) (mark Mp x k s) := by
    rw [interpret]
    show exec ιp () (mark Mp x k s) (t ()) = _
    rw [ht]
    exact exec_req_congr ιp () _ x () _ _ fun d hd => absurd (datOf_eq_none habn ▸ hd) nofun
  obtain ⟨hp, hs, -, -⟩ := assemble_first ιp () (mark Mp x k s) x () none habn
  rw [he, hp, hs, mark_self]
  exact ⟨rfl, rfl⟩

/-! ## Pins: the hypotheses are needed -/

/-- The all-refusal table. -/
def Φr : Table ιp () := fun x _ => mb x false

/-- The one-row domain of report lines 399-405: only the all-refusal table is legal. -/
def Ir : (ν : ιp.V) → Set (Table ιp ν) := fun _ => {Φr}

/-- The constant fault with the empty stranded set, typed by `strands` at the joint footprint. -/
def cq : Family ιp := fun _ _ => .fault vp.H ∅ (Finset.empty_subset _) (Path.nil _)

/-- The one-row domain has no normal base. -/
theorem base_Ir_empty (s : Table ιp ()) : s ∉ Base Ir () := fun hs => by
  have h := hs.2 .i ()
  rw [show s = Φr from hs.1] at h
  cases h

/-- Normal completion is needed (report lines 399-405). On the all-refusal domain the marker
and order hypotheses hold and the constant fault meets LP1 to LP5, because there is no normal
base; no source gives a fault on that row. -/
theorem comp_needed :
    HCode Mp Ir ∧ HOrd Mp Ir ∧ ¬ HComp Ir ∧ LegalProbe Mp Ir cq ∧
      ¬ ∃ t : Source ιp, ∀ ν Φ, Φ ∈ Ir ν → cq ν Φ = interpret ιp t ν Φ := by
  refine ⟨fun ν s _ _ hs => absurd hs (base_Ir_empty s), fun ν s hs => absurd hs (base_Ir_empty s),
    fun h => ?_, ⟨fun ν s hs => absurd hs (base_Ir_empty s), fun ν s hs => absurd hs
      (base_Ir_empty s), fun ν s _ hs => absurd hs (base_Ir_empty s),
      fun ν _ s _ _ _ hs => absurd hs (base_Ir_empty s),
      fun ν _ s _ _ hc => absurd hc.1 (base_Ir_empty s)⟩, fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := h () Φr rfl
    exact base_Ir_empty s hs.1
  · have h := congrArg kindOf (ht () Φr rfl)
    revert h
    simp only [interpret]
    show kindOf (cq () Φr) = kindOf (exec ιp () Φr (t ())) → False
    cases t () with
    | ret => exact nofun
    | req x q g =>
      rw [kindOf_exec_abn ιp () Φr x q g (by cases x <;> exact nofun)]
      cases x <;> exact nofun

/-- The plan that enters `i` and then enters `j` exactly when `h` is true. -/
def selPlan (h : Bool) : Plan ιp := .req .i () fun _ => if h then some () else none

/-- The hidden bit of the `i` body; `false` at an abnormal body. -/
def hidOf {ν : Unit} : Body ιp ν .i () → Bool
  | .normal _ _ y => y.2.2
  | _ => false

/-- The hidden-state mutant: the follow-up after `i` reads the hidden bit, which the datum
forgets. -/
def chid : Family ιp := fun ν Φ => exec ιp ν Φ (selPlan (hidOf (Φ .i ())))

/-- Two normal bases with one datum at `i` and two hidden bits. -/
def s₀ : Table ιp () := fun x _ => nb x true false

/-- The base with the hidden bit `true` at `i`. -/
def s₁ : Table ιp () := fun x => match x with
  | .i => fun _ => nb .i true true
  | .j => fun _ => nb .j true false

/-- The first pin base is a normal base. -/
theorem s₀_base : s₀ ∈ Base Iu () := ⟨trivial, fun x _ => by cases x <;> rfl⟩

/-- The second pin base is a normal base. -/
theorem s₁_base : s₁ ∈ Base Iu () := ⟨trivial, fun x _ => by cases x <;> rfl⟩

/-- The hidden-state family realizes one plan on the rows that each normal base completes. -/
theorem chid_local {s : Table ιp ()} {Φ : Table ιp ()} (hc : Completes Iu () Φ s) :
    chid () Φ = exec ιp () Φ (selPlan (hidOf (s .i ()))) := by
  refine exec_req_congr ιp () Φ .i () _ _ fun d hd => ?_
  rw [hc.2 .i () (kindOf_of_datOf ιp hd)]

/-- LP4 is needed in the completion form (the general analogue of `lp4_needed` of N2). The
hidden-state family meets LP1, LP2, LP3 and LP5 on the product domain, fails LP4 at two bases
with one datum and two hidden bits, and has no source. -/
theorem lp4_needed :
    ((∀ ν s, s ∈ Base Iu ν → kindOf (chid ν s) = .normal) ∧
      (∀ ν s, s ∈ Base Iu ν → ∃ L, Dec Mp chid ν s L) ∧
      (∀ ν s L, s ∈ Base Iu ν → Dec Mp chid ν s L → chid ν s = assemble ιp ν L s) ∧
      (∀ ν Φ s L, Φ ∈ Iu ν → Completes Iu ν Φ s → Dec Mp chid ν s L →
        chid ν Φ = assemble ιp ν L Φ)) ∧
      ¬ LegalProbe Mp Iu chid ∧ ¬ ∃ t : Source ιp, ∀ ν Φ, chid ν Φ = interpret ιp t ν Φ := by
  have hloc : ∀ (ν : ιp.V) s, s ∈ Base Iu ν → ∃ p : Plan ιp,
      ∀ Φ, Φ ∈ Iu ν → Completes Iu ν Φ s → chid ν Φ = exec ιp ν Φ p :=
    fun ν s _ => ⟨_, fun Φ _ hc => chid_local hc⟩
  have hnot : ¬ LegalProbe Mp Iu chid := fun h => by
    have d₀ := dec_of_local Mp s₀_base (fun _ _ => trivial) trivial
      fun Φ _ hc => chid_local (s := s₀) hc
    have d₁ := dec_of_local Mp s₁_base (fun _ _ => trivial) trivial
      fun Φ _ hc => chid_local (s := s₁) hc
    have hv := h.lp4 () () s₀ s₁ _ _ s₀_base s₁_base rfl d₀ d₁
    exact absurd (hv.2 .i () none (some ()) rfl rfl rfl) nofun
  exact ⟨local_sound Mp (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hloc, hnot,
    fun ⟨t, ht⟩ => hnot (legalProbe_of_source Mp (I := Iu) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => trivial) t fun ν Φ _ => ht ν Φ)⟩

/-- Recolour each fault to the empty stranded set, which `strands` admits. -/
def recolour {Y : Fam Bool} {H : Finset Bool} : T ud strands Y H → T ud strands Y H
  | .normal K τ y => .normal K τ y
  | .refuse K τ => .refuse K τ
  | .fault K _ _ τ => .fault K ∅ (Finset.empty_subset K) τ
  | .diverge K τ => .diverge K τ

/-- Recolouring keeps the constructor. -/
theorem kindOf_recolour {Y : Fam Bool} {H : Finset Bool} (t : T ud strands Y H) :
    kindOf (recolour t) = kindOf t := by
  cases t <;> rfl

/-- Recolouring empties the stranded set. -/
theorem stranded_recolour {Y : Fam Bool} {H : Finset Bool} (t : T ud strands Y H) :
    (recolour t).stranded = ∅ := by
  cases t <;> rfl

/-- No clause recolours. The family of the source `i` alone passes; the
same family with each fault recoloured to the empty stranded set has the same tags, decodes
alike, and fails LP5 at a marker row, whose fault strands the whole capture of `i`. -/
theorem recolour_rejected :
    LegalProbe Mp Iu (interpret ιp fun _ => selPlan false) ∧
      ¬ LegalProbe Mp Iu (fun ν Φ => recolour (interpret ιp (fun _ => selPlan false) ν Φ)) := by
  refine ⟨legalProbe_of_source Mp (I := Iu) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) _
    fun _ _ _ => rfl, fun h => ?_⟩
  have hd := dec_of_source Mp (fun _ => selPlan false) (c := interpret ιp fun _ => selPlan false)
    (fun _ _ _ => rfl) s₀_base (fun _ _ => trivial) trivial
  have hd' := (dec_congr Mp (c := fun ν Φ => recolour (interpret ιp (fun _ => selPlan false) ν Φ))
    (fun _ _ => kindOf_recolour _) (kindOf_recolour _) _).mpr hd
  have h5 := congrArg T.stranded (h.lp5 () (mark Mp .i ⟨0, Nat.one_pos⟩ s₀) s₀ _ trivial
    (completes_mark Mp s₀_base .i _) hd')
  rw [stranded_recolour] at h5
  have habn : kindOf (mark Mp .i ⟨0, Nat.one_pos⟩ s₀ .i ()) ≠ .normal := nofun
  rw [show runOf ιp (selPlan false) s₀ = .one .i () none from rfl] at h5
  exact absurd (h5.trans (assemble_first ιp () _ .i () none habn).2.1) (by decide)

/-! ## Agreement with the capture model at the corner -/

section Corner

/-- The corner exit of an answer through a reply map `ρ`: the tag, or the replies in order. -/
def exitVia (ρ : ι.D → Rep) {ν : ι.V} {H : Finset L} : T ι.S ι.P (fun _ => Pack ι ν) H → Exit
  | .normal _ _ p => .normal (p.got.map fun g => ρ (ι.dat g.pay))
  | .refuse .. => .refuse
  | .fault .. => .fault
  | .diverge .. => .diverge

/-- A recast keeps the corner exit. -/
theorem exitVia_recast (ρ : ι.D → Rep) {ν : ι.V} {H H' : Finset L} (h : H = H')
    (a : T ι.S ι.P (fun _ => Pack ι ν) H) : exitVia ρ (T.recast h a) = exitVia ρ a := by
  subst h
  rfl

/-- A path prefix keeps the corner exit. -/
theorem exitVia_after (ρ : ι.D → Rep) {ν : ι.V} {H K : Finset L} (τ : Path ι.S H K)
    (a : T ι.S ι.P (fun _ => Pack ι ν) K) : exitVia ρ (a.after τ) = exitVia ρ a := by
  cases a <;> rfl

/-- The corner exit of a request plan: the exit of the first body, then the exit of the second
body or the return. -/
theorem exitVia_exec (ρ : ι.D → Rep) (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (g : ι.D → Option (ι.Req x.other)) :
    exitVia ρ (exec ι ν Φ (.req x q g)) = exitThen (Φ x q) fun _ y =>
      match g (ι.dat y) with
      | none => .normal [ρ (ι.dat y)]
      | some q' => exitThen (Φ x.other q') fun _ y' => .normal [ρ (ι.dat y), ρ (ι.dat y')] := by
  simp only [exec]
  generalize Φ x q = b
  cases b with
  | normal K τ y =>
    have hK : Disjoint K ((ι.cap ν).K x.other) :=
      Finset.disjoint_of_subset_left (Sig.run_sub ι.S τ.2) ((ι.cap ν).disj x)
    rw [enterG_normal ι.hP x τ y hK, exitVia_recast, exitVia_after]
    simp only [exitThen]
    cases g (ι.dat y) with
    | none => rfl
    | some q' =>
      simp only [stage, closeG, exitVia_recast]
      generalize Φ x.other q' = b₂
      cases b₂ <;> rfl
  | _ => simp only [enterG, T.frame, T.bind, exitVia_recast]; rfl

variable (S : Sig L) (P : FaultPolicy L) (hP : FrameStable P) (Bun : Fam L)

/-- The payloads of the corner: a Boolean reply and a bundle at force, a unit reply at discard. -/
def corPay (ν : Val L) (x : Ident) : Op → Fam L
  | .F => PayF Bool Bun (ν.A x)
  | .D => PayD Unit

/-- The datum of a corner payload: its reply. -/
def corDat {ν : Val L} {x : Ident} : {o : Op} → {K : Finset L} → corPay Bun ν x o K → Rep
  | .F, _, y => .bool y.reply
  | .D, _, _ => .unit

/-- The corner interface over the capture model: the valuations of L3, one root view, the
requests `Op` and the reply as the datum (no observation). -/
def ιc : Iface L where
  S := S
  P := P
  hP := hP
  V := Val L
  cap ν := ν
  Z := Unit
  root _ := ()
  Req _ := Op
  Pay ν x o := corPay Bun ν x o
  D := Rep
  dat := corDat Bun

/-- A corner table as an interpretation of the capture model. -/
def toInterp {ν : Val L} (Φ : Table (ιc S P hP Bun) ν) : Interpν S P Bun ν :=
  ⟨Φ .i .F, Φ .i .D, Φ .j .F, Φ .j .D⟩

/-- The source of a control shape of the corner. -/
def ofTree : Tree → Source (ιc S P hP Bun)
  | .ret => fun _ => .ret
  | .enterF x kt kf => fun _ => .req x .F (branch kt kf)
  | .enterD x k => fun _ => .req x .D fun _ => k

/-- The evaluator of this module agrees with `evalν` of the capture model on the 25 control
shapes: the corner exits are equal on every table and every valuation. -/
theorem corner_agrees (t : Tree) (ν : Val L) (Φ : Table (ιc S P hP Bun) ν) :
    exitVia id (interpret (ιc S P hP Bun) (ofTree S P hP Bun t) ν Φ) =
      β (evalν hP t (toInterp S P hP Bun Φ)) := by
  have hF : ∀ x, (toInterp S P hP Bun Φ).bodyF x = Φ x .F := fun x => by cases x <;> rfl
  have hD : ∀ x, (toInterp S P hP Bun Φ).bodyD x = Φ x .D := fun x => by cases x <;> rfl
  cases t with
  | ret => rfl
  | enterF x kt kf =>
    rw [interpret]
    show exitVia id (exec (ιc S P hP Bun) ν Φ (Plan.req x Op.F (branch kt kf))) = _
    rw [exitVia_exec]
    simp only [evalν, β_enter, hF]
    congr 1
    funext K y
    rw [show (ιc S P hP Bun).dat y = Rep.bool y.reply from rfl]
    cases branch kt kf (Rep.bool y.reply) with
    | none => cases x <;> rfl
    | some o =>
      cases o with
      | F => simp only [follow, β_close, hF]; cases x <;> rfl
      | D => simp only [follow, β_close, hD]; cases x <;> rfl
  | enterD x k =>
    rw [interpret]
    show exitVia id (exec (ιc S P hP Bun) ν Φ (Plan.req x Op.D fun _ => k)) = _
    rw [exitVia_exec]
    simp only [evalν, β_enter, hD]
    congr 1
    funext K y
    cases k with
    | none => rfl
    | some o =>
      cases o with
      | F => simp only [follow, β_close, hF]; rfl
      | D => simp only [follow, β_close, hD]; rfl

end Corner

/-! ## Coverage as the provider obligation -/

/-- Normal completion gives first-view coverage for the selection of all normal bases at each
root view (`rootRows`). A completion of a legal table is a normal base with the same root view,
and it keeps each delivered datum of the table. -/
theorem coverage_of_hcomp (hcomp : HComp I) : Coverage I (rootRows I) := by
  intro ν Φ hΦ
  obtain ⟨s, hs⟩ := hcomp ν Φ hΦ
  refine ⟨⟨⟨ν, s⟩, rfl, hs.1⟩, fun x q d hd => ⟨⟨ν, s⟩, ⟨rfl, hs.1⟩, ?_⟩⟩
  show datOf ι (s x q) = some d
  rw [hs.2 x q (kindOf_of_datOf ι hd)]
  exact hd

/-- The selection of all normal bases at each root view meets `RefsBase`. -/
theorem refsBase_allBases : RefsBase I (rootRows I) := fun _ _ hb => hb

/-- TP-view with the selection of all normal bases: under normal completion and legal marker and
order rows at those bases, `ViewProbe` characterizes the source families. -/
theorem viewCovered_iff_of_hcomp (hcomp : HComp I) (hstar : RefsStar M I (rootRows I))
    (c : Family ι) :
    ViewProbe M I (rootRows I) c ↔ ∃ t : Source ι, ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ :=
  viewCovered_iff M refsBase_allBases hstar (coverage_of_hcomp hcomp) c

/-- The hole row of the pin interface: the reply `false` at `i` and the reply `true` at `j`. Both
bodies are normal. -/
def Φh : Table ιp () := fun x => match x with
  | .i => fun _ => nb .i false false
  | .j => fun _ => nb .j true false

/-- One reference for the one root view: the normal base `s₀`, whose reply at `i` is `true`. -/
def Bh : ιp.Z → Set (Σ μ : ιp.V, Table ιp μ) := fun _ => {⟨(), s₀⟩}

/-- The source of the hole pin: enter `i` and return. -/
def t₁ : Source ιp := fun _ => Sched.plan ιp (.one .i () none)

/-- The hole family: the return answer at each table with the reply `false` at `i`, and the
answer of `t₁` at each other table. -/
noncomputable def chole : Family ιp := fun ν Φ =>
  open Classical in
  if datOf ιp (Φ .i ()) = some false then exec ιp ν Φ .ret else interpret ιp t₁ ν Φ

/-- The tables without the reply `false` at `i`. -/
def Ih : (ν : ιp.V) → Set (Table ιp ν) := fun _ => {Φ | datOf ιp (Φ .i ()) ≠ some false}

/-- The reference `s₀` is a normal base of `Ih`. -/
theorem s₀_base_h : s₀ ∈ Base Ih () := ⟨(fun h => nomatch h), s₀_base.2⟩

/-- The single reference is a normal base of each domain that contains `s₀`. -/
theorem refsBase_h {J : (ν : ιp.V) → Set (Table ιp ν)} (hs : s₀ ∈ Base J ()) : RefsBase J Bh := by
  intro z b hb
  rw [Bh, Set.mem_singleton_iff] at hb
  subst hb
  exact ⟨rfl, hs⟩

/-- The marker rows and the order row of `s₀` have no reply `false` at `i`. -/
theorem refsStar_h : RefsStar Mp Ih Bh := by
  intro z b hb
  rw [Bh, Set.mem_singleton_iff] at hb
  subst hb
  refine ⟨fun x k => ?_, fun h => nomatch h⟩
  cases x
  · exact fun h => nomatch h
  · exact fun h => nomatch h

/-- On `Ih` the hole family is the family of `t₁`. -/
theorem chole_eq {ν : Unit} {Φ : Table ιp ν} (hΦ : Φ ∈ Ih ν) :
    chole ν Φ = interpret ιp t₁ ν Φ :=
  if_neg hΦ

/-- The reply of the pin interface as a corner reply. -/
def repOf : ιp.D → Rep := Rep.bool

/-- The exit of an execution at the hole row with a request plan is a normal exit with a
nonempty reply list. -/
theorem exitVia_hole (x : Ident) (q : ιp.Req x) (g : ιp.D → Option (ιp.Req x.other)) :
    exitVia repOf (exec ιp () Φh (.req x q g)) ≠ .normal [] := by
  rw [exitVia_exec]
  cases x <;> simp only [Φh, nb, exitThen] <;> split <;> simp [Ident.other]

/-- The product domain of the pin interface has normal completion. So the pin `coverage_needed`
fails by the reference selection, not by the domain. -/
theorem hcomp_Iu : HComp Iu := by
  intro ν Φ _
  classical
  refine ⟨fun x q => if kindOf (Φ x q) = .normal then Φ x q else
    Classical.choose (hnorm_p ν x q), ⟨trivial, fun x q => ?_⟩, fun x q h' => if_pos h'⟩
  show kindOf (if kindOf (Φ x q) = .normal then Φ x q else Classical.choose (hnorm_p ν x q)) = _
  split
  · assumption
  · exact Classical.choose_spec (hnorm_p ν x q)

/-- Coverage is needed in TP-view (register Q165, scoped half). On the product domain of the pin
interface, with one reference `s₀` whose reply at `i` is `true`, the hole row `Φh` has the reply
`false` at `i`. The references meet `RefsBase` and `RefsStar`, coverage fails at `Φh`, and the
hole family meets TP1 to TP5-view: TP5-view does not read `Φh`, because the head datum of `Φh`
differs from the datum of the reference. No source realizes the hole family: a source that
returns at the root gives the empty reply list at `s₀`, and a source that requests gives a
nonempty reply list at `Φh`, where the family returns. -/
theorem coverage_needed :
    ∃ (B : ιp.Z → Set (Σ μ : ιp.V, Table ιp μ)) (c : Family ιp),
      RefsBase Iu B ∧ RefsStar Mp Iu B ∧ ¬ Coverage Iu B ∧ ViewProbe Mp Iu B c ∧
        ¬ ∃ t : Source ιp, ∀ ν Φ, Φ ∈ Iu ν → c ν Φ = interpret ιp t ν Φ := by
  have hv := viewProbe_of_source Mp (refsBase_h s₀_base_h) refsStar_h t₁
    fun _ _ hΦ => chole_eq hΦ
  have hdec : Dec Mp chole () s₀ (runOf ιp (t₁ ()) s₀) :=
    dec_of_source Mp t₁ (fun _ _ hΦ => chole_eq hΦ) s₀_base_h
      (refsStar_h () ⟨(), s₀⟩ rfl).1 (refsStar_h () ⟨(), s₀⟩ rfl).2
  refine ⟨Bh, chole, refsBase_h s₀_base, fun _ _ _ => ⟨fun _ _ => trivial, trivial⟩,
    fun h => ?_, ⟨hv.tp1, hv.tp2, hv.tp3, hv.tp4, fun ν Φ b L hΦ hb hL ha => ?_⟩,
    fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨b, hb, hd⟩ := (h () Φh trivial).2 .i () false rfl
    rw [Bh, Set.mem_singleton_iff] at hb
    subst hb
    exact nomatch hd
  · by_cases hf : datOf ιp (Φ .i ()) = some false
    · rw [Bh, Set.mem_singleton_iff] at hb
      subst hb
      rw [dec_unique Mp hL hdec] at ha
      exact nomatch ha false hf
    · exact hv.tp5 ν Φ b L hf hb hL ha
  · have h₀ := congrArg (exitVia repOf) (ht () s₀ trivial)
    have hh := congrArg (exitVia repOf) (ht () Φh trivial)
    rw [chole_eq (show s₀ ∈ Ih () from fun h => nomatch h)] at h₀
    rw [show chole () Φh = exec ιp () Φh .ret from if_pos rfl] at hh
    simp only [interpret] at h₀ hh
    cases hp : t () with
    | ret =>
      rw [show t (ιp.root ()) = .ret from hp] at h₀
      exact nomatch h₀
    | req x q g =>
      rw [show t (ιp.root ()) = .req x q g from hp] at hh
      exact exitVia_hole x q g hh.symm

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.planFrom_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.planFrom_spec

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_complete

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_core_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.legalProbe_core_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.headAgree_runOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.headAgree_runOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewProbe_of_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewProbe_of_source

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewProbe_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewProbe_complete

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.datOf_eq_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.datOf_eq_none

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.head_of_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.head_of_used

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.lp4_of_lp2_lp5_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.lp4_of_lp2_lp5_view

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_core_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_core_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.uniform_of_legalProbe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.uniform_of_legalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.shield_of_legalProbe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.shield_of_legalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.baseline_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.baseline_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.hnorm_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.hnorm_p

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.marker_obligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.marker_obligation

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.base_Ir_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.base_Ir_empty

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.comp_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.comp_needed

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₀_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₀_base

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₁_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₁_base

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.chid_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.chid_local

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.lp4_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.lp4_needed

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.kindOf_recolour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.kindOf_recolour

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.stranded_recolour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.stranded_recolour

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.recolour_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.recolour_rejected

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_recast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_exec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_exec

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.corner_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.corner_agrees


/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.coverage_of_hcomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.coverage_of_hcomp

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsBase_allBases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsBase_allBases

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_iff_of_hcomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.viewCovered_iff_of_hcomp

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₀_base_h' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.s₀_base_h

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsBase_h' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsBase_h

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsStar_h' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.refsStar_h

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.chole_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.chole_eq

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_hole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.exitVia_hole

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.hcomp_Iu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.hcomp_Iu

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.coverage_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbeComplete.coverage_needed

end Minerva.Affect.TrajectoryTwoPortLegalProbeComplete

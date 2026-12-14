/-
Poset late families and principal guards.

The question. When is the late family of a fence system a poset
family, so that the projection law of `CanonicalWords`
(`canon_filter`) applies? Which skeletons of the base machine give one?

The answer. The criterion is semantic. The late family is closed under
intersection exactly when the effective late guard of every live
occurrence is principal on the reachable sets without it. On the base
machine a mint guard is always principal: before the mint, it is a
conjunction of exact frontier receipts. The obstructions are report
bounds that are not principal and received reports with two or more
sends.

What the module owns:

* principal effective guards and the criterion, for every monotone
  gate and for the late reading of every fence system (`Live`,
  `PrincipalEffectiveGuard`, `interClosed_iff_principal`,
  `lateFamily_interClosed_iff`); in an intersection-closed family, an
  enabling set of least size lies in every enabling set, and it is
  reachable (`principal_of_interClosed`,
  `exists_reachable_principal_guard`); with no top set, the criterion
  holds exactly when the reachable sets are the finite sets of live
  letters closed downward under the precedence
  (`interClosed_iff_finite_ideals`);
* strict stamps along runs: in a stamp, every other cited event has a
  smaller coordinate at the author (`StampStrict`,
  `stampStrict_runOn`); the testimony facts of a realized skeleton
  (`testimony_facts`);
* the mint frontier: in a realized skeleton, on every
  late-reachable set without a mint, the guard is the static checks,
  the previous own mint, and the exact receipts of the frontier
  (`Frontier`, `mint_guard_frontier_iff`); no spoiler runs before the
  mint (`contrib_le_target`);
* the base-machine criterion: the late family of a
  realized skeleton is a poset family exactly when its report bounds
  are principal on object ideals and each received report has exactly
  one send (`ReportBoundsPrincipal`, `UniqueSendWhenReceived`,
  `lateFamily_poset_iff_reports_principal`); then the late-reachable
  sets are the ideals of the precedence (`lateFamily_ideals`);
* the exhibits, decided: a report sent twice and received gives no
  poset family (`copySk_row`); a written receipt-plane disjunction
  collapses to one receipt (`orSk_row`); a mint with two candidate
  writers stays principal (`twoSk_row`); a principal set need not be
  reachable (`principal_witness_not_reachable_row`).

Placement. This module extends the existing schedule-language family
and adds no new family to the flat `MinervaOrder` tree. It is a leaf
after `FenceExtraction`. As in the other modules of the family, the
namespace follows the module name.

Statement discipline. Principal guards quantify over reachable sets
only. When the criterion holds, the least enabling set is a reachable
principal set; an arbitrary principal set need not be reachable. The
base-machine theorems carry realization as a premise. A report bound is
principal on object ideals: late-reachable sets of objects only. Report
occurrences write nothing and fence nothing, so this is the bound on
every reachable set. Delivery-plane bounds are principal always;
receipt-plane bounds need the test.

Non-claims. The polynomial recognition test (ND13) is not
proved here; it is mechanized in `Minerva.Order.PosetRecognition`:
saturate all letters except `d` for each `d`, collect the letters that
each letter needs, and check that each such set is feasible, in O(n³)
gate evaluations.
On a finite set of live letters the criterion is the classical
characterization of poset antimatroids: an antimatroid is a poset
antimatroid exactly when its feasible sets are closed under
intersection (Björner and Ziegler, Introduction to greedoids, in White
(ed.), Matroid Applications, CUP 1992, Proposition 8.7.7, p. 325, which
states it for greedoids as closure under union and intersection; every
antimatroid is union-closed; the poset greedoid is the ideal family of a
finite poset, Section 8.3.B, Example (1), p. 294; the chapter's notes,
p. 347, credit the proposition to Korte and Lovász, Polymatroid
greedoids, J. Combin. Theory Ser. B 38 (1985), section not opened). The
principal-guard form reads
intersection closure as a unique least enabler per live letter and
extends it to an arbitrary ambient type, where the reachable sets are
the finite ideals of a past-finite precedence on live letters.
`interClosed_iff_finite_ideals` states the downward closure; the order
properties of the precedence are not mechanized. The copy-chained
ordered family is not defined. The base machine is not claimed to
give a poset family in general: `copySk_row` refutes it.
-/
import MinervaOrder.FenceExtraction

namespace MinervaOrder

namespace FencePosetCriterion

open FiberConnectivity LocalPersistence FenceCompilation FenceBridge CanonicalWords

/-! ## Principal effective guards (ND12) -/

section Principal

variable {α : Type*} [DecidableEq α]

/-- A letter is live when some reachable set without it enables it. -/
def Live (G : α → Finset α → Prop) (x : α) : Prop := ∃ S, Reachable G S ∧ x ∉ S ∧ G x S

/-- **A principal effective guard.** On the reachable sets without `x`,
the gate enables `x` exactly when a fixed set lies inside. -/
def PrincipalEffectiveGuard (G : α → Finset α → Prop) (x : α) : Prop :=
  ∃ P : Finset α, ∀ S, Reachable G S → x ∉ S → (G x S ↔ P ⊆ S)

/-- A member of a reachable set ran at a reachable subset that lacked
it. -/
theorem exists_enabled_before {G : α → Finset α → Prop} {B : Finset α} (hB : Reachable G B)
    {x : α} (hx : x ∈ B) : ∃ R, Reachable G R ∧ R ⊆ B ∧ x ∉ R ∧ G x R := by
  induction hB with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | @insert S y hS hy hen ih =>
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨S, hS, Finset.subset_insert _ _, hy, hen⟩
    · obtain ⟨R, hR, hRS, hxR, hG⟩ := ih hx
      exact ⟨R, hR, hRS.trans (Finset.subset_insert _ _), hxR, hG⟩

variable (G : MonotoneGate α)

/-- **A reachable least enabler.** When the family is closed under
intersection, a live letter has a principal set that is reachable and
enables it: an enabling set of least size lies in every enabling set. -/
theorem exists_reachable_principal_guard
    (hi : InterClosed (family (monotone_locallyPersistent G))) {x : α} (hx : Live G.Enabled x) :
    ∃ P, Reachable G.Enabled P ∧ x ∉ P ∧ G.Enabled x P ∧
      ∀ S, Reachable G.Enabled S → x ∉ S → (G.Enabled x S ↔ P ⊆ S) := by
  classical
  have hlp := monotone_locallyPersistent G
  let C : ℕ → Prop := fun n => ∃ S, Reachable G.Enabled S ∧ x ∉ S ∧ G.Enabled x S ∧ S.card = n
  have hC : ∃ n, C n := let ⟨S, h₁, h₂, h₃⟩ := hx; ⟨_, S, h₁, h₂, h₃, rfl⟩
  obtain ⟨P, hP, hxP, hGP, hcard⟩ := Nat.find_spec hC
  refine ⟨P, hP, hxP, hGP, fun S hS hxS => ⟨fun hG => ?_, fun hPS => G.mono x P S hPS hGP⟩⟩
  have hPx : Reachable G.Enabled (insert x P) := Reachable.insert hP hxP hGP
  have hSx : Reachable G.Enabled (insert x S) := Reachable.insert hS hxS hG
  have hI : Reachable G.Enabled (P ∩ S) := hi P S hP hS
  have hIx : Reachable G.Enabled (insert x (P ∩ S)) := by
    have := hi _ _ hPx hSx
    rwa [← Finset.insert_inter_distrib] at this
  have hxI : x ∉ P ∩ S := fun h => hxP (Finset.mem_inter.mp h).1
  have hGI : G.Enabled x (P ∩ S) := (enabled_iff hlp hI hxI).mpr hIx
  have hle : Nat.find hC ≤ (P ∩ S).card := Nat.find_min' hC ⟨_, hI, hxI, hGI, rfl⟩
  have hsub : P ∩ S = P :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  rw [← hsub]
  exact Finset.inter_subset_right

/-- The least enabling set of a live letter, when the family is closed
under intersection: an enabling set of least size lies in every
enabling set. -/
theorem principal_of_interClosed (hi : InterClosed (family (monotone_locallyPersistent G)))
    {x : α} (hx : Live G.Enabled x) : PrincipalEffectiveGuard G.Enabled x :=
  let ⟨P, _, _, _, h⟩ := exists_reachable_principal_guard G hi hx
  ⟨P, h⟩

/-- Filtering a legal word to a reachable set keeps it legal when every
live letter has a principal guard. -/
theorem legal_filter_of_principal (hp : ∀ x, Live G.Enabled x → PrincipalEffectiveGuard G.Enabled x)
    {B : Finset α} (hB : Reachable G.Enabled B) :
    ∀ a : List α, Legal G.Enabled a → Legal G.Enabled (a.filter (· ∈ B)) := by
  intro a
  induction a using List.reverseRecOn with
  | nil => exact fun _ => trivial
  | append_singleton a x ih =>
    intro ha
    unfold Legal at ha
    rw [legalFrom_append, Finset.union_empty] at ha
    obtain ⟨ha, hxa, hGa, -⟩ := ha
    have hfa := ih ha
    rw [List.filter_append]
    by_cases hxB : x ∈ B
    · have hra : Reachable G.Enabled a.toFinset := by
        have := reachable_of_legalFrom Reachable.empty ha
        rwa [Finset.union_empty] at this
      have hrf : Reachable G.Enabled (a.filter (· ∈ B)).toFinset := by
        have := reachable_of_legalFrom Reachable.empty hfa
        rwa [Finset.union_empty] at this
      obtain ⟨P, hP⟩ := hp x ⟨_, hra, hxa, hGa⟩
      have hPa : P ⊆ a.toFinset := (hP _ hra hxa).mp hGa
      obtain ⟨R, hR, hRB, hxR, hGR⟩ := exists_enabled_before hB hxB
      have hPB : P ⊆ B := ((hP _ hR hxR).mp hGR).trans hRB
      have hxf : x ∉ (a.filter (· ∈ B)).toFinset := fun h =>
        hxa (List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp h)))
      have hPf : P ⊆ (a.filter (· ∈ B)).toFinset := fun y hy => by
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_toFinset.mp (hPa hy), by simpa using hPB hy⟩
      unfold Legal
      rw [show List.filter (fun y => decide (y ∈ B)) [x] = [x] by simp [hxB], legalFrom_append,
        Finset.union_empty]
      exact ⟨hfa, hxf, (hP _ hrf hxf).mpr hPf, trivial⟩
    · rw [show List.filter (fun y => decide (y ∈ B)) [x] = [] by simp [hxB], List.append_nil]
      exact hfa

/-- **ND12, the poset criterion.** The reachable family of a monotone
gate is closed under intersection exactly when every live letter has a
principal effective guard. -/
theorem interClosed_iff_principal :
    InterClosed (family (monotone_locallyPersistent G)) ↔
      ∀ x, Live G.Enabled x → PrincipalEffectiveGuard G.Enabled x := by
  refine ⟨fun hi x hx => principal_of_interClosed G hi hx, fun hp A B hA hB => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_legal_of_reachable hA
  have := reachable_of_legalFrom Reachable.empty (legal_filter_of_principal G hp hB a ha)
  rw [Finset.union_empty] at this
  show Reachable G.Enabled (a.toFinset ∩ B)
  convert this using 1
  ext y
  simp

/-- **ND12 for fence systems.** The late family of a fence system is
closed under intersection exactly when every live occurrence has a
principal effective late guard. -/
theorem lateFamily_interClosed_iff (S : FenceSystem α) :
    InterClosed (family S.late_locallyPersistent) ↔
      ∀ x, Live S.late x → PrincipalEffectiveGuard S.late x :=
  interClosed_iff_principal S.lateGate

/-- **Finite ideals, with no top set.** The reachable family of a
monotone gate is closed under intersection exactly when its reachable
sets are the finite sets of live letters that are closed downward
under the precedence. The ambient type can be infinite. -/
theorem interClosed_iff_finite_ideals :
    InterClosed (family (monotone_locallyPersistent G)) ↔
      ∀ S, (family (monotone_locallyPersistent G)).Feasible S ↔
        (∀ e ∈ S, Live G.Enabled e) ∧
          ∀ e ∈ S, ∀ d, Precedes (family (monotone_locallyPersistent G)) d e → d ∈ S := by
  constructor
  · intro hi S
    constructor
    · intro hS
      refine ⟨fun e he => ?_, fun e he d hde => hde S hS he⟩
      obtain ⟨R, hR, -, heR, hG⟩ := exists_enabled_before hS he
      exact ⟨R, hR, heR, hG⟩
    · rintro ⟨hlive, hdown⟩
      have key : ∀ T : Finset α, T ⊆ S → ∃ U, Reachable G.Enabled U ∧ T ⊆ U ∧ U ⊆ S := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          exact fun _ => ⟨∅, Reachable.empty, Finset.empty_subset _, Finset.empty_subset _⟩
        | insert e T _ ih =>
          intro hT
          have heS : e ∈ S := hT (Finset.mem_insert_self e T)
          obtain ⟨U, hU, hTU, hUS⟩ := ih ((Finset.subset_insert e T).trans hT)
          obtain ⟨P, hP, heP, hGP, hPS⟩ :=
            exists_reachable_principal_guard G hi (hlive e heS)
          have hM : Reachable G.Enabled (insert e P) := Reachable.insert hP heP hGP
          have hMS : insert e P ⊆ S := by
            refine Finset.insert_subset heS fun d hd => hdown e heS d fun R hR heR => ?_
            obtain ⟨Q, hQ, hQR, heQ, hGQ⟩ := exists_enabled_before hR heR
            exact hQR ((hPS Q hQ heQ).mp hGQ hd)
          refine ⟨U ∪ insert e P, reachable_union (monotone_locallyPersistent G) _ _ hU hM,
            Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self e P))
              (hTU.trans Finset.subset_union_left), Finset.union_subset hUS hMS⟩
      obtain ⟨U, hU, hSU, hUS⟩ := key S subset_rfl
      rw [Finset.Subset.antisymm hSU hUS]
      exact hU
  · intro h A B hA hB
    obtain ⟨hlA, hdA⟩ := (h A).mp hA
    obtain ⟨-, hdB⟩ := (h B).mp hB
    refine (h _).mpr ⟨fun e he => hlA e (Finset.mem_inter.mp he).1, fun e he d hde => ?_⟩
    rw [Finset.mem_inter] at he ⊢
    exact ⟨hdA e he.1 d hde, hdB e he.2 d hde⟩

end Principal

/-! ## The mint frontier (ND14) -/

section MintFrontier

open TwoPlaneRealizability
open FrontierRealizability (Cut czero)

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- **Strict stamps.** In a stamp, every other cited event has a smaller
coordinate at the stamp's author. -/
def StampStrict (c : Config P) : Prop :=
  ∀ a k b j, 1 ≤ k → k ≤ c.minted a → 1 ≤ j → j ≤ c.dep a k b → (b, j) ≠ (a, k) →
    c.dep b j a < k

omit [DecidableEq P] [Fintype P] in
theorem stampStrict_init : StampStrict (init P) := fun _ _ _ _ h₁ h₂ => by
  simp [init] at h₂
  omega

omit [Fintype P] in
/-- A step keeps stamps strict. -/
theorem stampStrict_apply {c : Config P} (hwf : WF c) (h : StampStrict c) (act : Act P) :
    StampStrict (apply c act) := by
  cases act with
  | mint a₀ =>
    intro a k b j hk hka hj hjk hne
    by_cases hnew : a = a₀ ∧ k = c.minted a₀ + 1
    · obtain ⟨rfl, rfl⟩ := hnew
      have hd : (apply c (.mint a)).dep a (c.minted a + 1) = mintKnow c a := by
        simp [apply]
      rw [hd] at hjk
      by_cases hba : b = a
      · subst hba
        have hj' : j ≤ c.minted b := by
          have : mintKnow c b b = c.minted b + 1 := by
            simp [mintKnow, hwf.observed_self_exact]
          have hjne : j ≠ c.minted b + 1 := fun e => hne (by rw [e])
          omega
        rw [dep_apply_eq c _ hj', hwf.dep_own b j hj hj']
        omega
      · have hj' : j ≤ c.minted b := by
          have : mintKnow c a b = c.observed a b := by simp [mintKnow, hba]
          have := hwf.no_future a b
          omega
        rw [dep_apply_eq c _ hj']
        have := hwf.dep_bounded b j hj hj' a
        omega
    · have hka' : k ≤ c.minted a := by
        by_cases ha : a = a₀
        · subst ha
          have e : (apply c (.mint a)).minted a = c.minted a + 1 := by simp [apply]
          rw [e] at hka
          have : k ≠ c.minted a + 1 := fun h => hnew ⟨rfl, h⟩
          omega
        · have e : (apply c (.mint a₀)).minted a = c.minted a := by simp [apply, ha]
          rwa [e] at hka
      rw [dep_apply_eq c _ hka'] at hjk
      have hjb : j ≤ c.minted b := le_trans hjk (hwf.dep_bounded a k hk hka' b)
      rw [dep_apply_eq c _ hjb]
      exact h a k b j hk hka' hj hjk hne
  | receive _ _ _ => exact h
  | deliver _ _ _ => exact h
  | send _ _ _ _ => exact h
  | recv _ _ _ _ => exact h

omit [Fintype P] in
theorem stampStrict_runOn : ∀ (c : Config P) (tr : List (Act P)), WF c → StampStrict c →
    TwoPlaneRealizability.Legal c tr → StampStrict (runOn c tr)
  | _, [], _, h, _ => h
  | c, act :: tr, hwf, h, ⟨hen, hl⟩ =>
    stampStrict_runOn (apply c act) tr (wf_apply hwf hen) (stampStrict_apply hwf h act) hl


/-- **The final state of a realization.** A realized skeleton has a
well-formed state with strict stamps that carries its invariant at the
full skeleton. -/
theorem realized_state (sk : Skeleton P) (hR : sk.Realized) :
    ∃ c : Config P, WF c ∧ StampStrict c ∧ sk.Inv c sk.occ := by
  obtain ⟨w, hw, hwE⟩ := hR
  rw [List.nil_append] at hw hwE
  have hinv := FenceExtraction.inv_of_admitsFrom sk (init P) ∅ w sk.inv_init hw
  rw [Finset.union_empty, hwE] at hinv
  exact ⟨_, hinv.wf, stampStrict_runOn _ _ wf_init stampStrict_init
    (sk.admitsFrom_legal _ _ _ hw), hinv⟩

/-- Facts about the testimonies of a realized skeleton. -/
theorem testimony_facts (sk : Skeleton P) (hR : sk.Realized) :
    (∀ a k, Occurrence.mint a k ∈ sk.occ ↔ 1 ≤ k ∧ ∃ k', k ≤ k' ∧ Occurrence.mint a k' ∈ sk.occ) ∧
    (∀ a k, Occurrence.mint a k ∈ sk.occ → sk.testimony a k a = k) ∧
    (∀ a k b j, Occurrence.mint a k ∈ sk.occ → 1 ≤ j → j ≤ sk.testimony a k b →
      Occurrence.mint b j ∈ sk.occ ∧ sk.testimony b j ≤ sk.testimony a k) ∧
    (∀ a k b j, Occurrence.mint a k ∈ sk.occ → 1 ≤ j → j ≤ sk.testimony a k b → (b, j) ≠ (a, k) →
      sk.testimony b j a < k) := by
  obtain ⟨c, hwf, hss, hinv⟩ := realized_state sk hR
  have hm := hinv.minted
  have hd : ∀ a k, Occurrence.mint a k ∈ sk.occ → c.dep a k = sk.testimony a k := fun a k h =>
    hinv.dep a k ((hm a k).mp h).1 ((hm a k).mp h).2
  refine ⟨fun a k => ⟨fun h => ⟨((hm a k).mp h).1, k, le_rfl, h⟩, fun ⟨h1, k', hk', h'⟩ =>
    (hm a k).mpr ⟨h1, le_trans hk' ((hm a k').mp h').2⟩⟩, fun a k h => ?_,
    fun a k b j h hj hjk => ?_,
    fun a k b j h hj hjk hne => ?_⟩
  · rw [← hd a k h]
    exact hwf.dep_own a k ((hm a k).mp h).1 ((hm a k).mp h).2
  · obtain ⟨hk1, hk⟩ := (hm a k).mp h
    rw [← hd a k h] at hjk ⊢
    have hjb : j ≤ c.minted b := le_trans hjk (hwf.dep_bounded a k hk1 hk b)
    have hb : Occurrence.mint b j ∈ sk.occ := (hm b j).mpr ⟨hj, hjb⟩
    rw [← hd b j hb]
    exact ⟨hb, hwf.dep_closed a k hk1 hk b j hj hjk⟩
  · obtain ⟨hk1, hk⟩ := (hm a k).mp h
    rw [← hd a k h] at hjk
    have hjb : j ≤ c.minted b := le_trans hjk (hwf.dep_bounded a k hk1 hk b)
    rw [← hd b j ((hm b j).mpr ⟨hj, hjb⟩)]
    exact hss a k b j hk1 hk hj hjk hne

/-! ### Late-reachable sets -/

theorem subset_occ_of_reachable {sk : Skeleton P} {S : Finset (Occ P)}
    (h : Reachable sk.system.late S) : S ⊆ sk.occ := by
  induction h with
  | empty => exact Finset.empty_subset _
  | insert _ _ hen ih => exact Finset.insert_subset hen.1.1 ih

/-- Every member of a late-reachable set has its guard there. -/
theorem guard_of_mem {sk : Skeleton P} {S : Finset (Occ P)} (h : Reachable sk.system.late S)
    {x : Occ P} (hx : x ∈ S) : sk.guard x S := by
  obtain ⟨R, -, hRS, -, hG⟩ := exists_enabled_before h hx
  exact sk.guard_mono x R S hRS hG.1.2

/-- A late-reachable set holds every fence source of its members. -/
theorem fence_closed {sk : Skeleton P} {S : Finset (Occ P)} (h : Reachable sk.system.late S)
    {r v : Occ P} (hr : r ∈ S) (hv : sk.fence v r) : v ∈ S := by
  obtain ⟨R, -, hRS, -, hG⟩ := exists_enabled_before h hr
  exact hRS (hG.2 v hv)

/-- **No spoiler before the mint.** Before a mint of the skeleton runs,
every executed writer stays below its target. -/
theorem contrib_le_target {sk : Skeleton P} {S : Finset (Occ P)} (h : Reachable sk.system.late S)
    {a : P} {k : ℕ} (he : Occurrence.mint a k ∈ sk.occ) (hne : Occurrence.mint a k ∉ S)
    {r : Occ P} (hr : r ∈ S) : sk.contrib a r ≤ sk.target a k := by
  by_contra hs
  exact hne (fence_closed h hr ⟨he, fun e => hne (e ▸ hr), hs⟩)

/-- The frontier of a mint: a cited station other than the author whose
cited event lies below no other event of the target. -/
def Frontier (sk : Skeleton P) (a : P) (k : ℕ) (b : P) : Prop :=
  b ≠ a ∧ 1 ≤ sk.testimony a k b ∧
    ∀ c, c ≠ b → 1 ≤ sk.target a k c → ¬sk.testimony a k b ≤ sk.testimony c (sk.target a k c) b

instance (sk : Skeleton P) (a : P) (k : ℕ) (b : P) : Decidable (Frontier sk a k b) := by
  unfold Frontier
  infer_instance

/-- **ND14, the mint frontier.** In a realized skeleton, on every
late-reachable set without a mint, the mint's guard is its static
checks, the previous own mint, and the exact receipts of its frontier.
A coordinate may have several candidate writers; the conjunction is
unique. -/
theorem mint_guard_frontier_iff (sk : Skeleton P) (hR : sk.Realized) {a : P} {k : ℕ}
    (he : Occurrence.mint a k ∈ sk.occ) {S : Finset (Occ P)} (hS : Reachable sk.system.late S)
    (hne : Occurrence.mint a k ∉ S) :
    sk.guard (.mint a k) S ↔ 1 ≤ k ∧ (k = 1 ∨ Occurrence.mint a (k - 1) ∈ S) ∧
      sk.testimony a k a = k ∧
      ∀ b, Frontier sk a k b → Occurrence.receive a b (sk.testimony a k b) ∈ S := by
  obtain ⟨Fm, F1, F2, F3⟩ := testimony_facts sk hR
  have hk1 : 1 ≤ k := ((Fm a k).mp he).1
  have hT : ∀ c, sk.target a k c = if c = a then k - 1 else sk.testimony a k c := fun _ => rfl
  -- the cited event of each station, in the skeleton, below the stamp
  have hobj : ∀ c, 1 ≤ sk.target a k c →
      Occurrence.mint c (sk.target a k c) ∈ sk.occ ∧
        sk.testimony c (sk.target a k c) ≤ sk.testimony a k := by
    intro c hc
    rw [hT] at hc ⊢
    split_ifs at hc ⊢ with hca
    · subst hca
      exact F2 c k c (k - 1) he hc (by rw [F1 c k he]; omega)
    · exact F2 a k c _ he hc le_rfl
  have hbelow : ∀ c, 1 ≤ sk.target a k c → sk.testimony c (sk.target a k c) ≤ sk.target a k := by
    intro c hc x
    obtain ⟨-, hle⟩ := hobj c hc
    rw [hT x]
    split_ifs with hxa
    · subst x
      have hne' : (c, sk.target a k c) ≠ (a, k) := by
        intro e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        rw [hT, if_pos rfl] at e
        omega
      have hc' : sk.target a k c ≤ sk.testimony a k c := by
        rw [hT]
        split_ifs with hcx
        · subst hcx; rw [F1 c k he]; omega
        · exact le_rfl
      exact Nat.le_sub_one_of_lt (F3 a k c _ he hc hc' hne')
    · exact hle x
  constructor
  · rintro ⟨h1, h2, h3, hW⟩
    refine ⟨h1, h2, h3, fun b hfb => ?_⟩
    obtain ⟨hba, hb1, hfr⟩ := hfb
    have hTb : sk.target a k b = sk.testimony a k b := by rw [hT, if_neg hba]
    obtain ⟨r, hr, hrb⟩ := hW b (by show 0 < sk.target a k b; rw [hTb]; omega)
    have hno := contrib_le_target hS he hne hr
    cases r with
    | mint a' k' =>
      exfalso
      have h0 : sk.contrib a (.mint a' k') b = 0 := by
        simp only [Skeleton.contrib]
        split_ifs with h₁
        · subst h₁
          simp [unitCut, hba]
        · rfl
      rw [h0, hTb] at hrb
      omega
    | receive t b' j' =>
      simp only [Skeleton.contrib] at hrb hno
      split_ifs at hrb hno with hta
      · subst hta
        obtain ⟨hj1, hmint⟩ := guard_of_mem hS hr
        have hj'occ := subset_occ_of_reachable hS hmint
        have hown := F1 b' j' hj'occ
        have hj'T : j' ≤ sk.target t k b' := by have := hno b'; rwa [hown] at this
        have hTb'1 : 1 ≤ sk.target t k b' := le_trans hj1 hj'T
        have hup : sk.testimony b' j' ≤ sk.testimony b' (sk.target t k b') :=
          (F2 b' _ b' j' (hobj b' hTb'1).1 hj1 (by rw [F1 b' _ (hobj b' hTb'1).1]; exact hj'T)).2
        by_cases hbb : b' = b
        · subst hbb
          have : j' = sk.testimony t k b' := by
            have h₁ := hno b'
            rw [hown, hTb] at h₁
            rw [hTb, hown] at hrb
            omega
          rw [this] at hr
          exact hr
        · exact absurd (le_trans (hTb ▸ hrb) (hup b)) (hfr b' hbb hTb'1)
      · simp [czero] at hrb
        omega
    | deliver _ _ _ => simp [Skeleton.contrib, czero] at hrb; omega
    | send _ _ => simp [Skeleton.contrib, czero] at hrb; omega
    | recv _ _ => simp [Skeleton.contrib, czero] at hrb; omega
  · rintro ⟨h1, h2, h3, hfront⟩
    refine ⟨h1, h2, h3, fun b hb => ?_⟩
    change 0 < sk.target a k b at hb
    by_cases hba : b = a
    · subst hba
      rw [hT, if_pos rfl] at hb
      have hprev : Occurrence.mint b (k - 1) ∈ S := h2.resolve_left (by omega)
      refine ⟨_, hprev, ?_⟩
      simp [Skeleton.contrib, unitCut, hT]
    · -- climb from the cited event of `b` to a frontier event or the previous mint
      have key : ∀ n c, (∑ x, sk.target a k x) - (∑ x, sk.testimony c (sk.target a k c) x) = n →
          1 ≤ sk.target a k c → sk.target a k b ≤ sk.testimony c (sk.target a k c) b →
          ∃ r ∈ S, sk.target a k b ≤ sk.contrib a r b := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro c hn hc hbc
          by_cases hca : c = a
          · subst hca
            have hTc : sk.target c k c = k - 1 := by rw [hT, if_pos rfl]
            rw [hTc] at hc hbc
            have hprev : Occurrence.mint c (k - 1) ∈ S := h2.resolve_left (by omega)
            obtain ⟨-, -, -, hW'⟩ := guard_of_mem hS hprev
            have hpos : 0 < sk.target c (k - 1) b := by
              show 0 < (if b = c then _ else _)
              rw [if_neg hba]
              omega
            obtain ⟨r, hr, hrb⟩ := hW' b hpos
            refine ⟨r, hr, le_trans ?_ hrb⟩
            show _ ≤ (if b = c then _ else _)
            rw [if_neg hba]
            exact hbc
          · have hTc : sk.target a k c = sk.testimony a k c := by rw [hT, if_neg hca]
            by_cases hfc : Frontier sk a k c
            · refine ⟨_, hfront c hfc, ?_⟩
              simp only [Skeleton.contrib, if_true]
              rw [← hTc]
              exact hbc
            · have : ∃ c', c' ≠ c ∧ 1 ≤ sk.target a k c' ∧
                  sk.testimony a k c ≤ sk.testimony c' (sk.target a k c') c := by
                by_contra hno
                exact hfc ⟨hca, hTc ▸ hc, fun c' h1' h2' h3' => hno ⟨c', h1', h2', h3'⟩⟩
              obtain ⟨c', hc'c, hc'1, hcc'⟩ := this
              rw [← hTc] at hcc'
              obtain ⟨hocc', -⟩ := hobj c' hc'1
              have hup : sk.testimony c (sk.target a k c) ≤ sk.testimony c' (sk.target a k c') :=
                (F2 c' _ c _ hocc' hc hcc').2
              have hlt : sk.testimony c (sk.target a k c) c' < sk.target a k c' := by
                have := F3 c' _ c _ hocc' hc hcc' (by
                  intro e; simp only [Prod.mk.injEq] at e; exact hc'c e.1.symm)
                exact this
              have hown' : sk.testimony c' (sk.target a k c') c' = sk.target a k c' := F1 _ _ hocc'
              have hsum : ∑ x, sk.testimony c (sk.target a k c) x <
                  ∑ x, sk.testimony c' (sk.target a k c') x :=
                Finset.sum_lt_sum (fun x _ => hup x) ⟨c', Finset.mem_univ _, by omega⟩
              have hbound : ∑ x, sk.testimony c' (sk.target a k c') x ≤ ∑ x, sk.target a k x :=
                Finset.sum_le_sum fun x _ => hbelow c' hc'1 x
              exact ih _ (by omega) c' rfl hc'1 (le_trans hbc (hup b))
      have hTb : sk.target a k b = sk.testimony a k b := by rw [hT, if_neg hba]
      have hob := hobj b hb
      exact key _ b rfl hb (by rw [F1 _ _ hob.1])

end MintFrontier

/-! ## The base-machine criterion (ND15) -/

section BaseMachine

open TwoPlaneRealizability
open FrontierRealizability (Cut czero)

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Filtering a legal word to a predicate keeps it legal when each kept
letter's gate survives the filter. -/
theorem legal_filter {α : Type*} [DecidableEq α] {G : α → Finset α → Prop} {K : α → Prop}
    [DecidablePred K] (hK : ∀ x S, K x → G x S → G x (S.filter K)) :
    ∀ w : List α, FiberConnectivity.Legal G w → FiberConnectivity.Legal G (w.filter K) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => trivial
  | append_singleton a x ih =>
    intro ha
    unfold FiberConnectivity.Legal at ha
    rw [legalFrom_append, Finset.union_empty] at ha
    obtain ⟨ha, hxa, hGa, -⟩ := ha
    rw [List.filter_append]
    by_cases hx : K x
    · unfold FiberConnectivity.Legal
      rw [show List.filter (fun y => decide (K y)) [x] = [x] by simp [hx], legalFrom_append,
        Finset.union_empty]
      refine ⟨ih ha, fun h => hxa ?_, ?_, trivial⟩
      · exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp h))
      · convert hK x _ hx hGa using 2
        ext y
        simp
    · rw [show List.filter (fun y => decide (K y)) [x] = [] by simp [hx], List.append_nil]
      exact ih ha

/-- Object occurrences: mints, object receipts, and deliveries. -/
def IsObject : Occ P → Prop
  | .mint _ _ => True
  | .receive _ _ _ => True
  | .deliver _ _ _ => True
  | .send _ _ => False
  | .recv _ _ => False

instance : DecidablePred (IsObject (P := P))
  | .mint _ _ => isTrue trivial
  | .receive _ _ _ => isTrue trivial
  | .deliver _ _ _ => isTrue trivial
  | .send _ _ => isFalse id
  | .recv _ _ => isFalse id

omit [Fintype P] in
/-- Only objects write the receipt plane. -/
theorem isObject_of_contrib_pos (sk : Skeleton P) {s b : P} {r : Occ P}
    (h : 0 < sk.contrib s r b) : IsObject r := by
  cases r with
  | mint _ _ => trivial
  | receive _ _ _ => trivial
  | deliver _ _ _ => simp [Skeleton.contrib, czero] at h
  | send _ _ => simp [Skeleton.contrib, czero] at h
  | recv _ _ => simp [Skeleton.contrib, czero] at h

omit [Fintype P] in
/-- A fence joins two objects: its source is a mint, and only objects
can spoil. -/
theorem isObject_of_fence (sk : Skeleton P) {v r : Occ P} (h : sk.fence v r) :
    IsObject v ∧ IsObject r := by
  obtain ⟨a, k, rfl⟩ := sk.fence_mint v r h
  refine ⟨trivial, ?_⟩
  obtain ⟨-, -, hs⟩ := h
  have hz : ∀ x : Cut P, czero P ≤ x := fun x b => Nat.zero_le _
  cases r with
  | mint _ _ => trivial
  | receive _ _ _ => trivial
  | deliver _ _ _ => trivial
  | send _ _ => exact hs (hz _)
  | recv _ _ => exact hs (hz _)

omit [Fintype P] in
/-- An object's guard reads objects only. -/
theorem guard_filter_isObject (sk : Skeleton P) {x : Occ P} (hx : IsObject x)
    {S : Finset (Occ P)} (h : sk.guard x S) : sk.guard x (S.filter IsObject) := by
  cases x with
  | mint a k =>
    obtain ⟨h1, h2, h3, hW⟩ := h
    refine ⟨h1, h2.imp_right fun h => Finset.mem_filter.mpr ⟨h, trivial⟩, h3, fun b hb => ?_⟩
    obtain ⟨r, hr, hrb⟩ := hW b hb
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, isObject_of_contrib_pos sk (lt_of_lt_of_le hb hrb)⟩, hrb⟩
  | receive s a k => exact ⟨h.1, Finset.mem_filter.mpr ⟨h.2, trivial⟩⟩
  | deliver s a k =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, Finset.mem_filter.mpr ⟨h2, trivial⟩,
      h3.imp_right fun h => Finset.mem_filter.mpr ⟨h, trivial⟩,
      fun b hb hb1 => Finset.mem_filter.mpr ⟨h4 b hb hb1, trivial⟩⟩
  | send _ _ => exact hx.elim
  | recv _ _ => exact hx.elim

omit [Fintype P] in
/-- A report bound reads objects only. -/
theorem lower_filter_isObject (sk : Skeleton P) {m : Report P} {S : Finset (Occ P)}
    (h : sk.lower m S) : sk.lower m (S.filter IsObject) := by
  intro b hb
  have := h b hb
  revert this
  cases m.2.2.1 with
  | receipt =>
    rintro ⟨r, hr, hrb⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, isObject_of_contrib_pos sk (lt_of_lt_of_le hb hrb)⟩, hrb⟩
  | delivery => exact fun h => Finset.mem_filter.mpr ⟨h, trivial⟩

/-- The late reading of a skeleton in set form. -/
theorem late_iff (sk : Skeleton P) (x : Occ P) (S : Finset (Occ P)) :
    sk.system.late x S ↔ (x ∈ sk.occ ∧ sk.guard x S) ∧ sk.occ.filter (sk.fence · x) ⊆ S := by
  refine and_congr_right fun _ => ⟨fun h v hv => h v (Finset.mem_filter.mp hv).2,
    fun h v hv => h (Finset.mem_filter.mpr ⟨sk.fence_mem v x hv, hv⟩)⟩

/-- The object part of a late-reachable set is late-reachable. -/
theorem reachable_filter_isObject (sk : Skeleton P) {S : Finset (Occ P)}
    (h : Reachable sk.system.late S) : Reachable sk.system.late (S.filter IsObject) := by
  obtain ⟨w, hw, rfl⟩ := exists_legal_of_reachable h
  have hl := legal_filter (G := sk.system.late) (K := IsObject) (fun x S hx hG =>
    ⟨⟨hG.1.1, guard_filter_isObject sk hx hG.1.2⟩, fun v hv =>
      Finset.mem_filter.mpr ⟨hG.2 v hv, (isObject_of_fence sk hv).1⟩⟩) w hw
  have := reachable_of_legalFrom Reachable.empty hl
  rw [Finset.union_empty, List.toFinset_filter] at this
  simpa using this

/-- The receipt plane bounds of a skeleton are principal on its object
ideals: for each sent report, a fixed set decides the bound on every
late-reachable set of objects. Delivery-plane bounds are principal
always. -/
def ReportBoundsPrincipal (sk : Skeleton P) : Prop :=
  ∀ m n, Occurrence.send m n ∈ sk.occ → ∃ K : Finset (Occ P), ∀ I,
    Reachable sk.system.late I → (∀ x ∈ I, IsObject x) → (sk.lower m I ↔ K ⊆ I)

/-- Each received report has exactly one send in the skeleton. -/
def UniqueSendWhenReceived (sk : Skeleton P) : Prop :=
  ∀ m n, Occurrence.recv m n ∈ sk.occ → ∀ y y', y ∈ sk.occ → y' ∈ sk.occ →
    Skeleton.IsSendOf m y → Skeleton.IsSendOf m y' → y = y'

/-- A live occurrence lies in the skeleton. -/
theorem mem_occ_of_live {sk : Skeleton P} {x : Occ P} (h : Live sk.system.late x) : x ∈ sk.occ :=
  let ⟨_, _, _, hG⟩ := h
  hG.1.1

/-- In a realized skeleton every occurrence is live. -/
theorem live_of_mem {sk : Skeleton P} (hR : sk.Realized) {x : Occ P} (hx : x ∈ sk.occ) :
    Live sk.system.late x :=
  let ⟨R, hR', _, hxR, hG⟩ := exists_enabled_before ((sk.realized_iff_reachable).mp hR) hx
  ⟨R, hR', hxR, hG⟩

/-- No fence ends at a report occurrence. -/
theorem fenceSet_eq_empty (sk : Skeleton P) {x : Occ P} (hx : ¬IsObject x) :
    sk.occ.filter (sk.fence · x) = ∅ :=
  Finset.filter_false_of_mem fun _ _ hv => hx (isObject_of_fence sk hv).2

/-- The objects of a realized skeleton, a send of a received report, and
that receipt form a late-reachable set. -/
theorem reachable_objects_send_recv (sk : Skeleton P) (hR : sk.Realized) {m : Report P}
    {y r : Occ P} (hy : y ∈ sk.occ) (hys : Skeleton.IsSendOf m y) (hr : r ∈ sk.occ)
    (hrr : ∃ n, r = .recv m n) :
    Reachable sk.system.late (insert r (insert y (sk.occ.filter IsObject))) := by
  have hfull := (sk.realized_iff_reachable).mp hR
  have hO := reachable_filter_isObject sk hfull
  obtain ⟨n₀, rfl⟩ : ∃ n₀, y = .send m n₀ := by
    cases y <;> first | exact absurd hys id | exact ⟨_, by rw [show _ = m from hys]⟩
  obtain ⟨n, rfl⟩ := hrr
  have hyO : Occurrence.send m n₀ ∉ sk.occ.filter IsObject := fun h => (Finset.mem_filter.mp h).2
  have hlow : sk.lower m (sk.occ.filter IsObject) := by
    obtain ⟨R, hR', hRo, -, hG⟩ := exists_enabled_before hfull hy
    have := lower_filter_isObject sk hG.1.2
    exact sk.guard_mono (.send m n₀) _ _ (Finset.filter_subset_filter _ hRo) this
  have hy0 : sk.occ.filter (sk.fence · (Occurrence.send m n₀)) = ∅ := fenceSet_eq_empty sk id
  have hr0 : sk.occ.filter (sk.fence · (Occurrence.recv m n)) = ∅ := fenceSet_eq_empty sk id
  have h1 := Reachable.insert hO hyO
    ((late_iff sk _ _).mpr ⟨⟨hy, hlow⟩, hy0 ▸ Finset.empty_subset _⟩)
  refine Reachable.insert h1 (by simp [IsObject]) ((late_iff sk _ _).mpr
    ⟨⟨hr, ⟨_, Finset.mem_insert_self _ _, rfl⟩⟩, hr0 ▸ Finset.empty_subset _⟩)

omit [DecidableEq P] [Fintype P] in
theorem not_isObject_of_isSendOf {m : Report P} {y : Occ P} (h : Skeleton.IsSendOf m y) :
    ¬IsObject y := by
  cases y <;> first | exact id | exact fun h' => h

/-- **ND15, the base-machine criterion.** The late family of a realized
skeleton is closed under intersection, so a poset family, exactly when
its report bounds are principal on object ideals and each received
report has exactly one send. -/
theorem lateFamily_poset_iff_reports_principal (sk : Skeleton P) (hR : sk.Realized) :
    InterClosed (family sk.system.late_locallyPersistent) ↔
      ReportBoundsPrincipal sk ∧ UniqueSendWhenReceived sk := by
  rw [lateFamily_interClosed_iff]
  constructor
  · intro hp
    refine ⟨fun m n hs => ?_, fun m n hr y y' hy hy' hys hys' => ?_⟩
    · obtain ⟨K, hK⟩ := hp _ (live_of_mem hR hs)
      refine ⟨K, fun I hI hIo => ?_⟩
      have hsI : Occurrence.send m n ∉ I := fun h => hIo _ h
      rw [← hK I hI hsI, late_iff, fenceSet_eq_empty sk id]
      exact ⟨fun h => ⟨⟨hs, h⟩, Finset.empty_subset _⟩, fun h => h.1.2⟩
    · by_contra hne
      have hi := (lateFamily_interClosed_iff sk.system).mpr hp
      have hAB := hi _ _ (reachable_objects_send_recv sk hR hy hys hr ⟨n, rfl⟩)
        (reachable_objects_send_recv sk hR hy' hys' hr ⟨n, rfl⟩)
      obtain ⟨z, hz, hzs⟩ := guard_of_mem (x := .recv m n) hAB
        (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩)
      have hzo := not_isObject_of_isSendOf hzs
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter] at hz
      obtain ⟨hzA, hzB⟩ := hz
      rcases hzA with rfl | rfl | hzA
      · exact hzs
      · rcases hzB with h | h | h
        · subst h; exact hzs
        · exact hne h
        · exact hzo h.2
      · exact hzo hzA.2
  · rintro ⟨h1, h2⟩ x hx
    have hxo := mem_occ_of_live hx
    obtain ⟨S₀, hS₀, hxS₀, hG₀⟩ := hx
    cases x with
    | mint a k =>
      obtain ⟨hk1, -, hown, -⟩ := hG₀.1.2
      refine ⟨((if k = 1 then ∅ else {Occurrence.mint a (k - 1)}) ∪
        (Finset.univ.filter (Frontier sk a k)).image
          (fun b => Occurrence.receive a b (sk.testimony a k b))) ∪
        sk.occ.filter (sk.fence · (.mint a k)), fun S hS hxS => ?_⟩
      rw [late_iff, mint_guard_frontier_iff sk hR hxo hS hxS]
      simp only [Finset.union_subset_iff, Finset.image_subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, -, hprev, -, hfr⟩, hF⟩
        refine ⟨⟨?_, hfr⟩, hF⟩
        split_ifs with hk
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr (hprev.resolve_left hk)
      · rintro ⟨⟨hprev, hfr⟩, hF⟩
        refine ⟨⟨hxo, hk1, ?_, hown, hfr⟩, hF⟩
        by_cases hk : k = 1
        · exact Or.inl hk
        · rw [if_neg hk, Finset.singleton_subset_iff] at hprev
          exact Or.inr hprev
    | receive s a k =>
      obtain ⟨hk1, -⟩ := hG₀.1.2
      refine ⟨{Occurrence.mint a k} ∪ sk.occ.filter (sk.fence · (.receive s a k)),
        fun S _ _ => ?_⟩
      rw [late_iff, Finset.union_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨_, _, h⟩, hF⟩ => ⟨h, hF⟩, fun ⟨h, hF⟩ => ⟨⟨hxo, hk1, h⟩, hF⟩⟩
    | deliver s a k =>
      obtain ⟨hk1, -⟩ := hG₀.1.2
      refine ⟨(({Occurrence.receive s a k} ∪
          (if k = 1 then ∅ else {Occurrence.deliver s a (k - 1)})) ∪
        (Finset.univ.filter (fun b => b ≠ a ∧ 1 ≤ sk.testimony a k b)).image
          (fun b => Occurrence.deliver s b (sk.testimony a k b))) ∪
        sk.occ.filter (sk.fence · (.deliver s a k)), fun S _ _ => ?_⟩
      rw [late_iff]
      simp only [Finset.union_subset_iff, Finset.singleton_subset_iff, Finset.image_subset_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, -, hrec, hprev, hd⟩, hF⟩
        refine ⟨⟨⟨hrec, ?_⟩, fun b hb => hd b hb.1 hb.2⟩, hF⟩
        split_ifs with hk
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr (hprev.resolve_left hk)
      · rintro ⟨⟨⟨hrec, hprev⟩, hd⟩, hF⟩
        refine ⟨⟨hxo, hk1, hrec, ?_, fun b hb hb1 => hd b ⟨hb, hb1⟩⟩, hF⟩
        by_cases hk : k = 1
        · exact Or.inl hk
        · rw [if_neg hk, Finset.singleton_subset_iff] at hprev
          exact Or.inr hprev
    | send m n =>
      obtain ⟨K, hK⟩ := h1 m n hxo
      have hKo : ∀ z ∈ K, IsObject z := by
        have hI := reachable_filter_isObject sk hS₀
        have hl := lower_filter_isObject sk hG₀.1.2
        have := (hK _ hI fun z hz => (Finset.mem_filter.mp hz).2).mp hl
        exact fun z hz => (Finset.mem_filter.mp (this hz)).2
      refine ⟨K, fun S hS _ => ?_⟩
      rw [late_iff, fenceSet_eq_empty sk id]
      have hI := reachable_filter_isObject sk hS
      have hKI := hK _ hI fun z hz => (Finset.mem_filter.mp hz).2
      constructor
      · rintro ⟨⟨-, hl⟩, -⟩
        exact (hKI.mp (lower_filter_isObject sk hl)).trans (Finset.filter_subset _ _)
      · intro hKS
        refine ⟨⟨hxo, sk.guard_mono (.send m n) _ _ (Finset.filter_subset _ _) (hKI.mpr
          fun z hz => Finset.mem_filter.mpr ⟨hKS hz, hKo z hz⟩)⟩, Finset.empty_subset _⟩
    | recv m n =>
      obtain ⟨y₀, hy₀, hy₀s⟩ := hG₀.1.2
      have hy₀o := subset_occ_of_reachable hS₀ hy₀
      refine ⟨{y₀}, fun S hS _ => ?_⟩
      rw [late_iff, fenceSet_eq_empty sk id, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨-, y, hy, hys⟩, -⟩
        rw [h2 m n hxo y y₀ (subset_occ_of_reachable hS hy) hy₀o hys hy₀s] at hy
        exact hy
      · exact fun h => ⟨⟨hxo, y₀, h, hy₀s⟩, Finset.empty_subset _⟩

/-- **The poset reading.** When the late family of a realized skeleton is
closed under intersection, its late-reachable sets are exactly the
ideals of its precedence on the skeleton. -/
theorem lateFamily_ideals (sk : Skeleton P) (hR : sk.Realized)
    (hi : InterClosed (family sk.system.late_locallyPersistent)) (S : Finset (Occ P)) :
    Reachable sk.system.late S ↔
      FloorFamily.IsIdeal (Precedes (family sk.system.late_locallyPersistent)) sk.occ S := by
  classical
  exact feasible_iff_isIdeal hi Reachable.empty ((sk.realized_iff_reachable).mp hR)
    (fun _ hS => subset_occ_of_reachable hS) S

end BaseMachine

/-! ## Exhibits -/

section Exhibits

open TwoPlaneRealizability
open FrontierRealizability (Cut czero)

/-- A zero-cut report from station `0` to station `1`. -/
def zeroReport : Report (Fin 2) := (0, 1, .receipt, czero (Fin 2))

/-- **The copy obstruction.** Two sends of one report and one receipt. -/
def copySk : Skeleton (Fin 2) where
  occ := {.send zeroReport 0, .send zeroReport 1, .recv zeroReport 0}
  testimony _ _ := czero (Fin 2)

/-- **The robust obstruction.** A realized skeleton with a report sent
twice and received is not a poset family: either send can serve the
receipt. -/
theorem copySk_row :
    copySk.Realized ∧ ¬UniqueSendWhenReceived copySk ∧
      ¬InterClosed (family copySk.system.late_locallyPersistent) := by
  have hR : copySk.Realized :=
    ⟨[.send zeroReport 0, .send zeroReport 1, .recv zeroReport 0], by decide, by decide⟩
  have hU : ¬UniqueSendWhenReceived copySk := fun h =>
    absurd (h zeroReport 0 (by decide) (.send zeroReport 0) (.send zeroReport 1) (by decide)
      (by decide) rfl rfl) (by decide)
  exact ⟨hR, hU, fun hi => hU ((lateFamily_poset_iff_reports_principal copySk hR).mp hi).2⟩

/-- A receipt-plane report from station `0` to station `1`: station
`1`'s coordinate at least one. -/
def orReport : Report (Fin 2) := (0, 1, .receipt, unitCut 1 1)

/-- **The collapsing disjunction** (R:550). Station `1` mints `B1` and
`B2`; station `0` receives them (`U`, `V`) and mints `A1`, which cites
`B1`; station `0` sends the report. The written bound reads `U or V`. -/
def orSk : Skeleton (Fin 2) where
  occ := {.mint 1 1, .mint 1 2, .receive 0 1 1, .receive 0 1 2, .mint 0 1, .send orReport 0}
  testimony a k b := if a = 1 then (if b = 1 then k else 0) else if k = 1 then 1 else 0

theorem orSk_realized : orSk.Realized :=
  ⟨[.mint 1 1, .receive 0 1 1, .mint 0 1, .mint 1 2, .receive 0 1 2, .send orReport 0],
    by decide, by decide⟩

theorem orSk_lower_iff (I : Finset (Occ (Fin 2))) :
    orSk.lower orReport I ↔ ∃ r ∈ I, 1 ≤ orSk.contrib 0 r 1 := by
  constructor
  · intro h
    exact h 1 (by decide)
  · intro h b hb
    fin_cases b
    · exact absurd hb (by decide)
    · exact h

/-- **The written disjunction collapses.** On the object ideals, the
report bound is the single receipt `U`: `V` is fenced after `A1`, and
`A1`'s frontier is `U`. The late family is a poset family, although the
written bound has two witnesses. -/
theorem orSk_row :
    orSk.lower orReport {.receive 0 1 1} ∧ orSk.lower orReport {.receive 0 1 2} ∧
      ReportBoundsPrincipal orSk ∧ InterClosed (family orSk.system.late_locallyPersistent) := by
  have hK : ReportBoundsPrincipal orSk := by
    intro m n hs
    have hm : m = orReport := by
      simp [orSk] at hs
      exact hs.1
    subst hm
    refine ⟨{.receive 0 1 1}, fun I hI _ => ?_⟩
    rw [orSk_lower_iff, Finset.singleton_subset_iff]
    have hocc := subset_occ_of_reachable hI
    have hw : ∀ r ∈ orSk.occ, 1 ≤ orSk.contrib 0 r 1 ↔
        r = .receive 0 1 1 ∨ r = .receive 0 1 2 := by decide
    constructor
    · rintro ⟨r, hr, hr1⟩
      rcases (hw r (hocc hr)).mp hr1 with rfl | rfl
      · exact hr
      · have hA1 : Occurrence.mint 0 1 ∈ I := fence_closed hI hr (by decide)
        obtain ⟨R, hR, hRI, hxR, hG⟩ := exists_enabled_before hI hA1
        have := (mint_guard_frontier_iff orSk orSk_realized (by decide) hR hxR).mp hG.1.2
        exact hRI (this.2.2.2 1 (by decide))
    · exact fun h => ⟨_, h, by decide⟩
  have hU : UniqueSendWhenReceived orSk := fun m n h => absurd h (by simp [orSk])
  exact ⟨(orSk_lower_iff _).mpr ⟨.receive 0 1 1, by simp, by decide⟩,
    (orSk_lower_iff _).mpr ⟨.receive 0 1 2, by simp, by decide⟩, hK,
    (lateFamily_poset_iff_reports_principal orSk orSk_realized).mpr ⟨hK, hU⟩⟩

/-- **Two candidate writers** (R:552). Station `1` mints `B1`; station
`2` receives it and mints `C1`; station `0` receives `B1` (`U`) and
`C1` (`V`) and mints `A1`, which cites both. -/
def twoSk : Skeleton (Fin 3) where
  occ := {.mint 1 1, .receive 2 1 1, .mint 2 1, .receive 0 1 1, .receive 0 2 1, .mint 0 1}
  testimony a k b :=
    if k = 1 then (if a = 1 then (if b = 1 then 1 else 0) else if a = 2 then
      (if b = 0 then 0 else 1) else 1) else 0

theorem twoSk_realized : twoSk.Realized :=
  ⟨[.mint 1 1, .receive 2 1 1, .mint 2 1, .receive 0 1 1, .receive 0 2 1, .mint 0 1],
    by decide, by decide⟩

/-- **A mint with two candidate writers stays principal.** Both `U` and
`V` supply `A1`'s coordinate at station `1`, and only `V` supplies
station `2`: the frontier of `A1` is station `2` alone, so the whole
guard is `V`. With no report, the late family is a poset family. -/
theorem twoSk_row :
    1 ≤ twoSk.contrib 0 (.receive 0 1 1) 1 ∧ 1 ≤ twoSk.contrib 0 (.receive 0 2 1) 1 ∧
      ¬Frontier twoSk 0 1 1 ∧ Frontier twoSk 0 1 2 ∧
      InterClosed (family twoSk.system.late_locallyPersistent) :=
  ⟨by decide, by decide, by decide, by decide,
    (lateFamily_poset_iff_reports_principal twoSk twoSk_realized).mpr
      ⟨fun m n h => absurd h (by simp [twoSk]), fun m n h => absurd h (by simp [twoSk])⟩⟩

/-- The chain gate on `Fin 3`: `0` is free, `1` needs `0`, and `2`
needs `1`. -/
def chainGate : MonotoneGate (Fin 3) where
  Enabled x S := ∀ y : Fin 3, y.val + 1 = x.val → y ∈ S
  mono _ _ _ hst h y hy := hst (h y hy)

theorem chainGate_enabled_iff (x : Fin 3) (S : Finset (Fin 3)) :
    chainGate.Enabled x S ↔ ∀ y : Fin 3, y.val + 1 = x.val → y ∈ S :=
  Iff.rfl

/-- A reachable set of the chain gate holds the predecessor of each
member. -/
theorem chainGate_reachable_closed {S : Finset (Fin 3)} (hS : Reachable chainGate.Enabled S) :
    ∀ x ∈ S, ∀ y : Fin 3, y.val + 1 = x.val → y ∈ S := by
  induction hS with
  | empty => exact fun x hx => absurd hx (Finset.notMem_empty x)
  | insert _ _ hen ih =>
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_of_mem (hen y hy)
    · exact Finset.mem_insert_of_mem (ih x hx y hy)

/-- **A principal set need not be reachable.** For the chain
gate, `{1}` is a principal set of the guard of `2` on the reachable
sets without `2`, and `{1}` is not reachable; the reachable least
enabler is `{0, 1}`. -/
theorem principal_witness_not_reachable_row :
    Live chainGate.Enabled 2 ∧
      (∀ S, Reachable chainGate.Enabled S → (2 : Fin 3) ∉ S →
        (chainGate.Enabled 2 S ↔ ({1} : Finset (Fin 3)) ⊆ S)) ∧
      ¬Reachable chainGate.Enabled {1} ∧ Reachable chainGate.Enabled {0, 1} := by
  have h0 : Reachable chainGate.Enabled {0} := by
    have := Reachable.insert (E := chainGate.Enabled) Reachable.empty (Finset.notMem_empty 0)
      ((chainGate_enabled_iff _ _).mpr (by decide))
    rwa [show insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} by decide] at this
  have h01 : Reachable chainGate.Enabled {0, 1} := by
    have := Reachable.insert h0 (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)))
      ((chainGate_enabled_iff _ _).mpr (by decide))
    rwa [show insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} by decide] at this
  refine ⟨⟨{0, 1}, h01, by decide, (chainGate_enabled_iff _ _).mpr (by decide)⟩,
    fun S _ _ => ?_, fun h => ?_, h01⟩
  · rw [chainGate_enabled_iff, Finset.singleton_subset_iff]
    refine ⟨fun h => h 1 rfl, fun h y hy => ?_⟩
    obtain rfl : y = 1 := by
      revert y
      decide
    exact h
  · exact absurd (chainGate_reachable_closed h 1 (by decide) 0 rfl) (by decide)

end Exhibits

end FencePosetCriterion

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FencePosetCriterion.exists_enabled_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.exists_enabled_before

/-- info: 'MinervaOrder.FencePosetCriterion.exists_reachable_principal_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.exists_reachable_principal_guard

/-- info: 'MinervaOrder.FencePosetCriterion.principal_of_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.principal_of_interClosed

/-- info: 'MinervaOrder.FencePosetCriterion.legal_filter_of_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.legal_filter_of_principal

/-- info: 'MinervaOrder.FencePosetCriterion.interClosed_iff_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.interClosed_iff_principal

/-- info: 'MinervaOrder.FencePosetCriterion.lateFamily_interClosed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.lateFamily_interClosed_iff

/-- info: 'MinervaOrder.FencePosetCriterion.interClosed_iff_finite_ideals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.interClosed_iff_finite_ideals

/-- info: 'MinervaOrder.FencePosetCriterion.stampStrict_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.stampStrict_init

/-- info: 'MinervaOrder.FencePosetCriterion.stampStrict_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.stampStrict_apply

/-- info: 'MinervaOrder.FencePosetCriterion.stampStrict_runOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.stampStrict_runOn

/-- info: 'MinervaOrder.FencePosetCriterion.realized_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.realized_state

/-- info: 'MinervaOrder.FencePosetCriterion.testimony_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.testimony_facts

/-- info: 'MinervaOrder.FencePosetCriterion.subset_occ_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.subset_occ_of_reachable

/-- info: 'MinervaOrder.FencePosetCriterion.guard_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.guard_of_mem

/-- info: 'MinervaOrder.FencePosetCriterion.fence_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.fence_closed

/-- info: 'MinervaOrder.FencePosetCriterion.contrib_le_target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.contrib_le_target

/-- info: 'MinervaOrder.FencePosetCriterion.mint_guard_frontier_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.mint_guard_frontier_iff

/-- info: 'MinervaOrder.FencePosetCriterion.legal_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.legal_filter

/-- info: 'MinervaOrder.FencePosetCriterion.isObject_of_contrib_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.isObject_of_contrib_pos

/-- info: 'MinervaOrder.FencePosetCriterion.isObject_of_fence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.isObject_of_fence

/-- info: 'MinervaOrder.FencePosetCriterion.guard_filter_isObject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.guard_filter_isObject

/-- info: 'MinervaOrder.FencePosetCriterion.lower_filter_isObject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.lower_filter_isObject

/-- info: 'MinervaOrder.FencePosetCriterion.late_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.late_iff

/-- info: 'MinervaOrder.FencePosetCriterion.reachable_filter_isObject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.reachable_filter_isObject

/-- info: 'MinervaOrder.FencePosetCriterion.mem_occ_of_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.mem_occ_of_live

/-- info: 'MinervaOrder.FencePosetCriterion.live_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.live_of_mem

/-- info: 'MinervaOrder.FencePosetCriterion.fenceSet_eq_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.fenceSet_eq_empty

/-- info: 'MinervaOrder.FencePosetCriterion.reachable_objects_send_recv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.reachable_objects_send_recv

/-- info: 'MinervaOrder.FencePosetCriterion.not_isObject_of_isSendOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.not_isObject_of_isSendOf

/-- info: 'MinervaOrder.FencePosetCriterion.lateFamily_poset_iff_reports_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.lateFamily_poset_iff_reports_principal

/-- info: 'MinervaOrder.FencePosetCriterion.lateFamily_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.lateFamily_ideals

/-- info: 'MinervaOrder.FencePosetCriterion.copySk_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.copySk_row

/-- info: 'MinervaOrder.FencePosetCriterion.orSk_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.orSk_realized

/-- info: 'MinervaOrder.FencePosetCriterion.orSk_lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.orSk_lower_iff

/-- info: 'MinervaOrder.FencePosetCriterion.orSk_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.orSk_row

/-- info: 'MinervaOrder.FencePosetCriterion.twoSk_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.twoSk_realized

/-- info: 'MinervaOrder.FencePosetCriterion.twoSk_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.twoSk_row

/-- info: 'MinervaOrder.FencePosetCriterion.chainGate_enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.chainGate_enabled_iff

/-- info: 'MinervaOrder.FencePosetCriterion.chainGate_reachable_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.chainGate_reachable_closed

/-- info: 'MinervaOrder.FencePosetCriterion.principal_witness_not_reachable_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FencePosetCriterion.principal_witness_not_reachable_row

end MinervaOrder

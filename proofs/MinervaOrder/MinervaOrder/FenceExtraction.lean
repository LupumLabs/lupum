/-
Skeleton extraction and the realization premise ( intake, slice
G3).

The question. `FenceBridge` proves that the run prefixes of a realized
skeleton are the late words (`runPrefix_iff_late`), and that
realization is late-reachability of the full skeleton
(`realized_iff_reachable`). Which skeletons are realized?

What the module owns:

* occurrence labels of an action list, intrinsic and computed along the
  run (`labelOne`, `label`), and the skeleton a run carries (`ofRun`);
  a label maps back to its action (`act_labelOne`);
* extraction: a legal run of the base machine with no repeated object
  receipt is a complete run of the skeleton it carries, so that
  skeleton is realized, and every prefix of the labelled run is a run
  prefix (`admitsFrom_label`, `ofRun_admits`, `ofRun_realized`,
  `ofRun_runPrefix`). Under semantics (a) the run fixes the
  observation, so the run itself discharges the realization premise of
  `FenceBridge`;
* the frame lemma: along every action list from genesis, a testimony
  row with index zero or above the author count keeps its initial
  value (`runOn_dep_frame`, `runOn_dep_inactive`); with
  `TwoPlaneRealizability.dep_runOn_eq`, an active row is frozen once
  minted;
* labels are a function of the action multiset: permuting the actions
  permutes the labels (`label_perm`);
* fixed-skeleton invariance: two runs of one
  skeleton with one executed set carry one skeleton
  (`ofRun_eq_of_admits_support_eq`, `ofRun_eq_of_runPrefix_support_eq`);
  a legal swap inside the late family keeps the extracted skeleton
  (`ofRun_swap_invariant`); every complete run of `ofRun tr` carries
  `ofRun tr` again (`ofRun_complete_ofRun`). No copy order enters: the
  state equation `FenceBridge.Skeleton.Inv` fixes the active rows, and
  the frame lemma fixes the others;
* the exhibits on two stations, decided: two openers that cite each
  other, a proposed skeleton that no run realizes
  (`citeSk_not_realized`); realization is a property of the
  testimonies, not of a configuration. A raw machine swap of a receipt
  and a mint, with no report copies, changes testimony
  (`raw_swap_changes_testimony_row`).

Placement. This module extends the existing schedule-language family
and adds no new family to the flat `MinervaOrder` tree. It is a leaf
after `FenceBridge`. As in the other modules of the family, the
namespace follows the module name.

Premises. Runs start at genesis. The extracted run has no repeated
object receipt (`(tr.flatMap receivedBy).Nodup`). The machine admits a
repeated object receipt, but an occurrence names each object receipt
once, so a run that repeats one has no labelled skeleton run.

Non-claims. Raw legal swaps of the machine are not claimed to keep
`ofRun`: the raw-swap exhibit refutes it. Exact recovery of the
labelled word, which needs copy order, is not stated. No normalized
extractor is defined; prefixes are judged against the skeleton itself.
Runs with a repeated object receipt are outside the extraction premise.
No Rust code extracts a skeleton.
-/
import MinervaOrder.FenceBridge

namespace MinervaOrder

namespace FenceExtraction

open FiberConnectivity LocalPersistence FenceCompilation FenceBridge TwoPlaneRealizability
open FrontierRealizability (Cut czero)

/-! ### Skeleton extraction: a run realizes the skeleton it carries

Labels are intrinsic. A mint is named by the index it authors, an
object receipt and a delivery by station and event, a report send or
receipt by its payload and the number of earlier copies. No position
in the run enters a label. -/

section Extraction

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- The payload of a report receipt. -/
def recvdBy : Act P → List (Report P)
  | .recv d s pl v => [(s, d, pl, v)]
  | _ => []

/-- The object receipt of a receive action. -/
def receivedBy : Act P → List (P × P × ℕ)
  | .receive s a k => [(s, a, k)]
  | _ => []

/-- The occurrence label of one action at a state, after the report
receipts `recvs`. -/
def labelOne (c : Config P) (recvs : List (Report P)) : Act P → Occ P
  | .mint a => .mint a (c.minted a + 1)
  | .receive s a k => .receive s a k
  | .deliver s a k => .deliver s a k
  | .send s d pl v => .send (s, d, pl, v) (c.mail.count (s, d, pl, v))
  | .recv d s pl v => .recv (s, d, pl, v) (recvs.count (s, d, pl, v))

/-- Occurrence labels along an action list. -/
def label : Config P → List (Report P) → List (Act P) → List (Occ P)
  | _, _, [] => []
  | c, recvs, act :: tr => labelOne c recvs act :: label (apply c act) (recvs ++ recvdBy act) tr

/-- The skeleton a run carries: its labelled occurrences and its final
testimonies. -/
def ofRun (tr : List (Act P)) : Skeleton P where
  occ := (label (init P) [] tr).toFinset
  testimony := (runOn (init P) tr).dep

/-- An action's label maps back to the action. -/
theorem act_labelOne (c : Config P) (recvs : List (Report P)) :
    ∀ act : Act P, actOf (labelOne c recvs act) = act
  | .mint _ => rfl
  | .receive _ _ _ => rfl
  | .deliver _ _ _ => rfl
  | .send _ _ _ _ => rfl
  | .recv _ _ _ _ => rfl

/-- **The extraction induction.** Start from a well-formed
configuration and an executed set whose mints, deliveries, and sends
lie below the configuration's counters, whose report receipts lie below
their counts in `recvs`, and whose object receipts the run does not
repeat. Then the labels of a legal run with no repeated object receipt
are admitted by every skeleton that holds them and carries the run's
final testimonies, and they map back to the run. -/
theorem admitsFrom_label (sk : Skeleton P) :
    ∀ (c : Config P) (S : Finset (Occ P)) (recvs : List (Report P)) (tr : List (Act P)),
      WF c → TwoPlaneRealizability.Legal c tr →
      (∀ a k, Occurrence.mint a k ∈ S → k ≤ c.minted a) →
      (∀ s a k, Occurrence.deliver s a k ∈ S → k ≤ c.delivered s a) →
      (∀ m n, Occurrence.send m n ∈ S → n < c.mail.count m) →
      (∀ m n, Occurrence.recv m n ∈ S → n < recvs.count m) →
      (∀ s a k, Occurrence.receive s a k ∈ S → (s, a, k) ∉ tr.flatMap receivedBy) →
      (tr.flatMap receivedBy).Nodup →
      sk.testimony = (runOn c tr).dep →
      (∀ x ∈ label c recvs tr, x ∈ sk.occ) →
      sk.AdmitsFrom c S (label c recvs tr) ∧ (label c recvs tr).map actOf = tr
  | _, _, _, [], _, _, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | c, S, recvs, act :: tr, hwf, hl, hmint, hdel, hsend, hrecv, hrcv, hnd, htest, hocc => by
    have hen : Enabled c act := hl.1
    have hact := act_labelOne c recvs act
    have hfresh : labelOne c recvs act ∉ S := by
      cases act with
      | mint a => exact fun h => by have := hmint a _ h; omega
      | receive s a k => exact fun h => hrcv s a k h (by simp [receivedBy])
      | deliver s a k =>
        exact fun h => by have := hdel s a k h; have := hen.2.1; omega
      | send s d pl v => exact fun h => by have := hsend _ _ h; omega
      | recv d s pl v => exact fun h => by have := hrecv _ _ h; omega
    have hfit : sk.Fits c (labelOne c recvs act) := by
      cases act with
      | mint a =>
        refine ⟨rfl, ?_⟩
        rw [htest]
        show mintKnow c a = (runOn (apply c (.mint a)) tr).dep a (c.minted a + 1)
        rw [dep_runOn_eq _ tr (by show c.minted a + 1 ≤ if a = a then c.minted a + 1 else _; simp)]
        show mintKnow c a = if a = a ∧ c.minted a + 1 = c.minted a + 1 then mintKnow c a else _
        simp
      | receive s a k => trivial
      | deliver s a k => trivial
      | send s d pl v => trivial
      | recv d s pl v => trivial
    have hwf' : WF (apply c act) := wf_apply hwf hen
    obtain ⟨hrest, hmap⟩ := admitsFrom_label sk (apply c act) (insert (labelOne c recvs act) S)
      (recvs ++ recvdBy act) tr hwf' hl.2
      (by
        intro a k h
        rcases Finset.mem_insert.mp h with h | h
        · cases act with
          | mint b =>
            simp only [labelOne, Occurrence.mint.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            show _ ≤ if a = a then c.minted a + 1 else _
            simp
          | _ => simp [labelOne] at h
        · exact le_trans (hmint a k h) (minted_le_apply c act a))
      (by
        intro s a k h
        rcases Finset.mem_insert.mp h with h | h
        · cases act with
          | deliver t b j =>
            simp only [labelOne, Occurrence.deliver.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [deliver_unit_increment hwf hen a]
            simp
          | _ => simp [labelOne] at h
        · exact le_trans (hdel s a k h) (delivered_le_apply c act s a))
      (by
        intro m n h
        cases act with
        | send s d pl v =>
          show n < ((s, d, pl, v) :: c.mail).count m
          rcases Finset.mem_insert.mp h with h | h
          · simp only [labelOne, Occurrence.send.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [List.count_cons_self]
            omega
          · exact lt_of_lt_of_le (hsend m n h) List.count_le_count_cons
        | mint a =>
          rcases Finset.mem_insert.mp h with h | h
          · simp [labelOne] at h
          · exact hsend m n h
        | receive s a k =>
          rcases Finset.mem_insert.mp h with h | h
          · simp [labelOne] at h
          · exact hsend m n h
        | deliver s a k =>
          rcases Finset.mem_insert.mp h with h | h
          · simp [labelOne] at h
          · exact hsend m n h
        | recv d s pl v =>
          rcases Finset.mem_insert.mp h with h | h
          · simp [labelOne] at h
          · exact hsend m n h)
      (by
        intro m n h
        rw [List.count_append]
        rcases Finset.mem_insert.mp h with h | h
        · cases act with
          | recv d s pl v =>
            simp only [labelOne, Occurrence.recv.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [recvdBy]
          | _ => simp [labelOne] at h
        · have := hrecv m n h
          omega)
      (by
        intro s a k h hmem
        rcases Finset.mem_insert.mp h with h | h
        · cases act with
          | receive t b j =>
            simp only [labelOne, Occurrence.receive.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [List.flatMap_cons, receivedBy, List.singleton_append] at hnd
            exact (List.nodup_cons.mp hnd).1 hmem
          | _ => simp [labelOne] at h
        · exact hrcv s a k h (by rw [List.flatMap_cons]; exact List.mem_append_right _ hmem))
      (by
        rw [List.flatMap_cons] at hnd
        exact (List.nodup_append.mp hnd).2.1)
      htest
      (fun x hx => hocc x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨hfresh, hocc _ List.mem_cons_self, by rw [hact]; exact hen, hfit,
      by rw [hact]; exact hrest⟩, ?_⟩
    rw [label, List.map_cons, hact, hmap]

/-- **Extraction.** A legal run of the base machine whose object
receipts do not repeat is a complete run of the skeleton it carries. -/
theorem ofRun_admits (tr : List (Act P)) (hl : TwoPlaneRealizability.Legal (init P) tr)
    (hrec : (tr.flatMap receivedBy).Nodup) :
    (ofRun tr).Admits (label (init P) [] tr) ∧ (label (init P) [] tr).map actOf = tr :=
  admitsFrom_label (ofRun tr) (init P) ∅ [] tr wf_init hl (by simp) (by simp) (by simp)
    (by simp) (by simp) hrec rfl (fun x hx => List.mem_toFinset.mpr hx)

/-- **Every legal run with no repeated object receipt realizes its
skeleton.** -/
theorem ofRun_realized (tr : List (Act P)) (hl : TwoPlaneRealizability.Legal (init P) tr)
    (hrec : (tr.flatMap receivedBy).Nodup) : (ofRun tr).Realized :=
  ⟨label (init P) [] tr, (ofRun_admits tr hl hrec).1, rfl⟩

/-- Every prefix of a labelled run is a run prefix of its skeleton. -/
theorem ofRun_runPrefix {tr : List (Act P)} (hl : TwoPlaneRealizability.Legal (init P) tr)
    (hrec : (tr.flatMap receivedBy).Nodup) {u : List (Occ P)} (hu : u <+: label (init P) [] tr) :
    (ofRun tr).RunPrefix u := by
  obtain ⟨v, hv⟩ := hu
  exact ⟨v, hv ▸ (ofRun_admits tr hl hrec).1, by rw [hv]; rfl⟩

end Extraction

/-! ### The frame lemma

A mint writes only the row of the index it authors. Rows with index
zero or above the author count keep their initial value. -/

section Invariance

variable {P : Type*} [DecidableEq P] [Fintype P]

omit [Fintype P] in
/-- A transition writes no inactive testimony row: a row with index zero
or above the new author count keeps its value. -/
theorem dep_apply_inactive (c : Config P) (act : Act P) {a : P} {k : ℕ}
    (hk : ¬(1 ≤ k ∧ k ≤ (apply c act).minted a)) : (apply c act).dep a k = c.dep a k := by
  cases act with
  | mint b =>
    show (if a = b ∧ k = c.minted b + 1 then mintKnow c b else c.dep a k) = c.dep a k
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hk ⟨by omega, by show _ ≤ if a = a then _ else _; simp⟩
  | receive _ _ _ => rfl
  | deliver _ _ _ => rfl
  | send _ _ _ _ => rfl
  | recv _ _ _ _ => rfl

omit [Fintype P] in
/-- Inactive rows stay initial from every state whose inactive rows are
initial. -/
theorem runOn_dep_inactive_of :
    ∀ (tr : List (Act P)) (c : Config P),
      (∀ a k, ¬(1 ≤ k ∧ k ≤ c.minted a) → c.dep a k = czero P) →
      ∀ a k, ¬(1 ≤ k ∧ k ≤ (runOn c tr).minted a) → (runOn c tr).dep a k = czero P
  | [], _, hc => hc
  | act :: tr, c, hc => by
    refine runOn_dep_inactive_of tr (apply c act) fun a k hk => ?_
    rw [dep_apply_inactive c act hk]
    exact hc a k fun h => hk ⟨h.1, le_trans h.2 (minted_le_apply c act a)⟩

omit [Fintype P] in
/-- Inactive rows stay at their initial value along every action list
from genesis. -/
theorem runOn_dep_inactive (tr : List (Act P)) {a : P} {k : ℕ}
    (hk : ¬(1 ≤ k ∧ k ≤ (runOn (init P) tr).minted a)) :
    (runOn (init P) tr).dep a k = czero P :=
  runOn_dep_inactive_of tr (init P) (fun _ _ _ => rfl) a k hk

omit [Fintype P] in
/-- **The frame lemma.** Along every action list from genesis, a
testimony row is the initial row unless its index is active. With
`TwoPlaneRealizability.dep_runOn_eq`, an active row is frozen once
minted. -/
theorem runOn_dep_frame (tr : List (Act P)) (a : P) (k : ℕ) :
    (runOn (init P) tr).dep a k =
      if 1 ≤ k ∧ k ≤ (runOn (init P) tr).minted a then (runOn (init P) tr).dep a k
      else czero P := by
  split_ifs with hk
  · rfl
  · exact runOn_dep_inactive tr hk

/-! ### Labels depend on the action multiset -/

/-- Labels read only the author counts, the mail counts, and the report
receipt counts. -/
theorem label_congr :
    ∀ (tr : List (Act P)) (c c' : Config P) (recvs recvs' : List (Report P)),
      c.minted = c'.minted → (∀ m, c.mail.count m = c'.mail.count m) →
      (∀ m, recvs.count m = recvs'.count m) → label c recvs tr = label c' recvs' tr
  | [], _, _, _, _, _, _, _ => rfl
  | act :: tr, c, c', recvs, recvs', hm, hmail, hr => by
    rw [label, label]
    congr 1
    · cases act with
      | mint a => simp [labelOne, hm]
      | receive _ _ _ => rfl
      | deliver _ _ _ => rfl
      | send s d pl v => simp [labelOne, hmail]
      | recv d s pl v => simp [labelOne, hr]
    · apply label_congr tr
      · cases act with
        | mint a => funext b; simp [apply, hm]
        | _ => exact hm
      · cases act with
        | send s d pl v => intro m; simp [apply, List.count_cons, hmail]
        | _ => exact hmail
      · intro m
        rw [List.count_append, List.count_append, hr]

/-- Distinct actions do not change each other's labels. -/
theorem labelOne_apply_of_ne (c : Config P) (recvs : List (Report P)) {x y : Act P} (hxy : x ≠ y) :
    labelOne (apply c y) (recvs ++ recvdBy y) x = labelOne c recvs x := by
  cases x with
  | mint a =>
    cases y with
    | mint b =>
      have hab : a ≠ b := fun h => hxy (h ▸ rfl)
      simp [labelOne, apply, hab]
    | _ => rfl
  | receive _ _ _ => rfl
  | deliver _ _ _ => rfl
  | send s d pl v =>
    cases y with
    | send s' d' pl' v' =>
      have : (s', d', pl', v') ≠ (s, d, pl, v) := fun h => by
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact hxy rfl
      simp [labelOne, apply, this]
    | _ => rfl
  | recv d s pl v =>
    cases y with
    | recv d' s' pl' v' =>
      have : (s', d', pl', v') ≠ (s, d, pl, v) := fun h => by
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact hxy rfl
      simp [labelOne, recvdBy, List.count_append, this]
    | _ => simp [labelOne, recvdBy]

omit [Fintype P] in
/-- Two actions in either order leave the same author counts. -/
theorem minted_apply_comm (c : Config P) (x y : Act P) :
    (apply (apply c x) y).minted = (apply (apply c y) x).minted := by
  funext b
  cases x <;> cases y <;> simp only [apply]
  all_goals split_ifs <;> subst_vars <;> first | omega | simp_all

/-- Two actions in either order leave the same mail counts. -/
theorem mail_count_apply_comm (c : Config P) (x y : Act P) (m : Report P) :
    (apply (apply c x) y).mail.count m = (apply (apply c y) x).mail.count m := by
  cases x <;> cases y <;> simp only [apply, List.count_cons]
  all_goals omega

/-- **Labels are a function of the action multiset**: permuting the
actions permutes the labels. -/
theorem label_perm {tr tr' : List (Act P)} (h : tr.Perm tr') :
    ∀ (c : Config P) (recvs : List (Report P)), (label c recvs tr).Perm (label c recvs tr') := by
  induction h with
  | nil => exact fun _ _ => List.Perm.refl _
  | cons x _ ih => exact fun c recvs => (ih _ _).cons _
  | swap x y l =>
    intro c recvs
    by_cases hxy : x = y
    · subst hxy
      exact List.Perm.refl _
    · show (labelOne c recvs y :: labelOne (apply c y) (recvs ++ recvdBy y) x :: _).Perm
        (labelOne c recvs x :: labelOne (apply c x) (recvs ++ recvdBy x) y :: _)
      rw [labelOne_apply_of_ne c recvs hxy, labelOne_apply_of_ne c recvs (Ne.symm hxy)]
      refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
      rw [label_congr l (apply (apply c y) x) (apply (apply c x) y)
        (recvs ++ recvdBy y ++ recvdBy x) (recvs ++ recvdBy x ++ recvdBy y)
        (minted_apply_comm c y x) (mail_count_apply_comm c y x)
        (fun m => by simp only [List.count_append]; omega)]
  | trans _ _ ih₁ ih₂ => exact fun c recvs => (ih₁ c recvs).trans (ih₂ c recvs)

/-! ### Fixed-skeleton invariance

The state equation fixes the author counts and the active rows as
functions of the executed set; the frame lemma fixes the other rows;
labels depend on the action multiset only. So one executed set of one
skeleton fixes the extracted skeleton. -/

/-- The state equation along a skeleton run: the invariant holds after
every admitted word. -/
theorem inv_of_admitsFrom (sk : Skeleton P) :
    ∀ (c : Config P) (S : Finset (Occ P)) (w : List (Occ P)), sk.Inv c S → sk.AdmitsFrom c S w →
      sk.Inv (runOn c (w.map actOf)) (w.toFinset ∪ S)
  | _, _, [], h, _ => by
    rw [List.map_nil, runOn, List.toFinset_nil, Finset.empty_union]
    exact h
  | c, S, x :: w, h, ⟨hx, _, hen, hfit, hw⟩ => by
    have := inv_of_admitsFrom sk _ _ w (h.step sk hx hen hfit) hw
    rwa [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert]

omit [Fintype P] in
/-- One executed set fixes the author counts. -/
theorem minted_eq_of_inv {sk : Skeleton P} {c c' : Config P} {S : Finset (Occ P)}
    (h : sk.Inv c S) (h' : sk.Inv c' S) : c.minted = c'.minted := by
  funext a
  have h₁ := (h.minted a (c.minted a)).symm.trans (h'.minted a (c.minted a))
  have h₂ := (h.minted a (c'.minted a)).symm.trans (h'.minted a (c'.minted a))
  omega

omit [Fintype P] in
/-- **One executed set fixes the testimonies.** Two runs from genesis
whose states carry the invariant of one skeleton at one executed set
have equal testimony rows: active rows are the skeleton testimony, and
inactive rows are initial by the frame lemma. -/
theorem dep_eq_of_inv {sk : Skeleton P} {tr tr' : List (Act P)} {S : Finset (Occ P)}
    (h : sk.Inv (runOn (init P) tr) S) (h' : sk.Inv (runOn (init P) tr') S) :
    (runOn (init P) tr).dep = (runOn (init P) tr').dep := by
  have hm := minted_eq_of_inv h h'
  funext a k
  by_cases hk : 1 ≤ k ∧ k ≤ (runOn (init P) tr).minted a
  · rw [h.dep a k hk.1 hk.2, h'.dep a k hk.1 (hm ▸ hk.2)]
  · rw [runOn_dep_inactive tr hk, runOn_dep_inactive tr' (hm ▸ hk)]

/-- **Equal support, equal skeleton.** Two runs of one skeleton with one
executed set carry one skeleton. No copy order enters. -/
theorem ofRun_eq_of_admits_support_eq {sk : Skeleton P} {u v : List (Occ P)}
    (hu : sk.Admits u) (hv : sk.Admits v) (hs : u.toFinset = v.toFinset) :
    ofRun (u.map actOf) = ofRun (v.map actOf) := by
  have hnu := (legalFrom_nodup ∅ u ((sk.admits_iff_early u).mp hu)).1
  have hnv := (legalFrom_nodup ∅ v ((sk.admits_iff_early v).mp hv)).1
  have hp : u.Perm v := (List.perm_ext_iff_of_nodup hnu hnv).mpr fun x => by
    rw [← List.mem_toFinset, hs, List.mem_toFinset]
  have iu := inv_of_admitsFrom sk (init P) ∅ u sk.inv_init hu
  have iv := inv_of_admitsFrom sk (init P) ∅ v sk.inv_init hv
  rw [Finset.union_empty] at iu iv
  rw [hs] at iu
  unfold ofRun
  congr 1
  · exact List.toFinset_eq_of_perm _ _ (label_perm (hp.map actOf) (init P) [])
  · exact dep_eq_of_inv iu iv

/-- **Fixed-skeleton invariance (ND16).** Two run prefixes of one
skeleton with one executed set carry one skeleton. -/
theorem ofRun_eq_of_runPrefix_support_eq {sk : Skeleton P} {u v : List (Occ P)}
    (hu : sk.RunPrefix u) (hv : sk.RunPrefix v) (hs : u.toFinset = v.toFinset) :
    ofRun (u.map actOf) = ofRun (v.map actOf) := by
  obtain ⟨u', hu', -⟩ := hu
  obtain ⟨v', hv', -⟩ := hv
  exact ofRun_eq_of_admits_support_eq (sk.admitsFrom_append_left _ _ u u' hu')
    (sk.admitsFrom_append_left _ _ v v' hv') hs

/-- **Swap invariance.** A legal swap inside a fixed skeleton's late
family keeps the extracted skeleton. -/
theorem ofRun_swap_invariant {sk : Skeleton P} {u v : List (Occ P)} (hu : sk.RunPrefix u)
    (hstep : Step (family sk.system.late_locallyPersistent) u v) :
    ofRun (u.map actOf) = ofRun (v.map actOf) :=
  ofRun_eq_of_runPrefix_support_eq hu (sk.step_runPrefix hu.realized hstep)
    (List.toFinset_eq_of_perm _ _ hstep.1.perm)

/-- **Complete recovery (ND17).** Let a legal run with no repeated
object receipt carry a skeleton. Every complete run of that skeleton
carries the same skeleton. No copy order is needed. -/
theorem ofRun_complete_ofRun {tr : List (Act P)} (hl : TwoPlaneRealizability.Legal (init P) tr)
    (hrec : (tr.flatMap receivedBy).Nodup) {w : List (Occ P)} (hw : (ofRun tr).Admits w)
    (hfull : w.toFinset = (ofRun tr).occ) : ofRun (w.map actOf) = ofRun tr := by
  obtain ⟨hadm, hmap⟩ := ofRun_admits tr hl hrec
  calc ofRun (w.map actOf) = ofRun ((label (init P) [] tr).map actOf) :=
        ofRun_eq_of_admits_support_eq hw hadm hfull
    _ = ofRun tr := by rw [hmap]

end Invariance

/-! ### The realization premise on two stations -/

section MachineExhibits

/-- Two openers that cite each other. -/
def citeSk : Skeleton (Fin 2) where
  occ := {.mint 0 1, .mint 1 1, .receive 0 1 1, .receive 1 0 1}
  testimony _ k := if k = 1 then fun _ => 1 else czero (Fin 2)

/-- **Realization is a premise.** No occurrence of the cyclic skeleton
can run first from genesis, so the skeleton has no complete run, and
its full skeleton is not late-reachable. The failure is in the
proposed testimonies, not in the machine: every reachable
configuration is well formed (`wf_apply`). -/
theorem citeSk_not_realized :
    ¬citeSk.Realized ∧ ¬Reachable citeSk.system.late citeSk.occ := by
  have hfirst : ∀ x ∈ citeSk.occ,
      ¬(Enabled (init (Fin 2)) (actOf x) ∧ citeSk.Fits (init (Fin 2)) x) := by
    decide
  have hR : ¬citeSk.Realized := by
    rintro ⟨w, hw, hwE⟩
    rw [List.nil_append] at hw hwE
    cases w with
    | nil => exact absurd hwE (by decide)
    | cons x w =>
      obtain ⟨-, hocc, hen, hfit, -⟩ := hw
      exact hfirst x hocc ⟨hen, hfit⟩
  exact ⟨hR, fun h => hR ((citeSk.realized_iff_reachable).mpr h)⟩

/-- Station `1` opens; station `0` receives the opener, then opens. -/
def rawTr : List (Act (Fin 2)) := [.mint 1, .receive 0 1 1, .mint 0]

/-- The same actions, station `0` opens before the receipt. -/
def rawTr' : List (Act (Fin 2)) := [.mint 1, .mint 0, .receive 0 1 1]

/-- **A raw machine swap changes testimony.** Both traces are legal and
differ by one adjacent swap; they carry one occurrence set and no report
copies. Station `0`'s opener cites station `1`'s opener in the first
trace and not in the second, so the extracted skeletons differ. Copy
order cannot repair this: the swap is not a swap inside one skeleton's
late family. -/
theorem raw_swap_changes_testimony_row :
    TwoPlaneRealizability.Legal (init (Fin 2)) rawTr ∧
      TwoPlaneRealizability.Legal (init (Fin 2)) rawTr' ∧ AdjSwap rawTr rawTr' ∧
      (ofRun rawTr).occ = (ofRun rawTr').occ ∧ (ofRun rawTr).testimony 0 1 1 = 1 ∧
      (ofRun rawTr').testimony 0 1 1 = 0 ∧ ofRun rawTr ≠ ofRun rawTr' := by
  have hsw : AdjSwap rawTr rawTr' := ⟨[.mint 1], _, _, [], rfl, rfl⟩
  have h₁ : (ofRun rawTr).testimony 0 1 1 = 1 := by decide
  have h₂ : (ofRun rawTr').testimony 0 1 1 = 0 := by decide
  refine ⟨by decide, by decide, hsw,
    List.toFinset_eq_of_perm _ _ (label_perm hsw.perm (init (Fin 2)) []), h₁, h₂, fun h => ?_⟩
  rw [h, h₂] at h₁
  exact absurd h₁ (by decide)

end MachineExhibits

end FenceExtraction

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FenceExtraction.act_labelOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.act_labelOne

/-- info: 'MinervaOrder.FenceExtraction.admitsFrom_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.admitsFrom_label

/-- info: 'MinervaOrder.FenceExtraction.ofRun_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_admits

/-- info: 'MinervaOrder.FenceExtraction.ofRun_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_realized

/-- info: 'MinervaOrder.FenceExtraction.ofRun_runPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_runPrefix

/-- info: 'MinervaOrder.FenceExtraction.citeSk_not_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.citeSk_not_realized

/-- info: 'MinervaOrder.FenceExtraction.dep_apply_inactive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.dep_apply_inactive

/-- info: 'MinervaOrder.FenceExtraction.runOn_dep_inactive_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.runOn_dep_inactive_of

/-- info: 'MinervaOrder.FenceExtraction.runOn_dep_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.runOn_dep_inactive

/-- info: 'MinervaOrder.FenceExtraction.runOn_dep_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.runOn_dep_frame

/-- info: 'MinervaOrder.FenceExtraction.label_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.label_congr

/-- info: 'MinervaOrder.FenceExtraction.labelOne_apply_of_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.labelOne_apply_of_ne

/-- info: 'MinervaOrder.FenceExtraction.minted_apply_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.minted_apply_comm

/-- info: 'MinervaOrder.FenceExtraction.mail_count_apply_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.mail_count_apply_comm

/-- info: 'MinervaOrder.FenceExtraction.label_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.label_perm

/-- info: 'MinervaOrder.FenceExtraction.inv_of_admitsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.inv_of_admitsFrom

/-- info: 'MinervaOrder.FenceExtraction.minted_eq_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.minted_eq_of_inv

/-- info: 'MinervaOrder.FenceExtraction.dep_eq_of_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.dep_eq_of_inv

/-- info: 'MinervaOrder.FenceExtraction.ofRun_eq_of_admits_support_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_eq_of_admits_support_eq

/-- info: 'MinervaOrder.FenceExtraction.ofRun_eq_of_runPrefix_support_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_eq_of_runPrefix_support_eq

/-- info: 'MinervaOrder.FenceExtraction.ofRun_swap_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_swap_invariant

/-- info: 'MinervaOrder.FenceExtraction.ofRun_complete_ofRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.ofRun_complete_ofRun

/-- info: 'MinervaOrder.FenceExtraction.raw_swap_changes_testimony_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FenceExtraction.raw_swap_changes_testimony_row

end MinervaOrder

import Kripke.JoinAdmission
import Minerva.Verification.KripkeJoin

/-!
# Admission policies as finite mutex/join script laws

Validated raw indices project to their exact finite resources. Held bitmaps
interpret executed prefixes, and indexed consuming occurrences interpret the
global one-use join policy. Balance and linearity remain observations rather
than constructor requirements. These facts concern the executable script model.
-/

namespace Minerva.Verification.KripkeJoinAdmission

open Aeneas Aeneas.Std Result
open minerva Minerva.Process.Deadlock
open Minerva.Verification.KripkeJoin
open Kripke.Join (Valid InRange recordRef heldAfter ThreadsWF Released Consumes UniqueJoins)

variable (p : deadlock.join.Programs)

/-! ## Held prefixes -/

/-- The raw bitmap and the projected held set agree lock by lock. -/
theorem heldAfter_iff (u : List deadlock.join.Op) (hu : ∀ op ∈ u, InRange p op)
    (l : Lock p) :
    (heldAfter p.locks.val u)[l.val]? = some true ↔
      l ∈ Join.held (u.pmap (opOf p) hu) := by
  suffices key : ∀ (h : List Bool) (H : Finset (Lock p)), h.length = p.locks.val →
      (∀ m : Lock p, h[m.val]? = some true ↔ m ∈ H) → ∀ m : Lock p,
      (u.foldl recordRef h)[m.val]? = some true ↔
        m ∈ (u.pmap (opOf p) hu).foldl Join.record H by
    simpa only [heldAfter, Join.held] using
      key (List.replicate p.locks.val false) ∅ (by simp)
        (fun m => by simp [m.isLt]) l
  induction u with
  | nil =>
    intro h H _ hH m
    simpa only [List.foldl_nil, List.pmap_nil] using hH m
  | cons op rest ih =>
    intro h H hlen hH
    simp only [List.foldl_cons, List.pmap_cons]
    have hop := hu op List.mem_cons_self
    have hrest : ∀ op' ∈ rest, InRange p op' :=
      fun op' hop' => hu op' (List.mem_cons_of_mem _ hop')
    refine ih hrest (recordRef h op) (Join.record H (opOf p op hop)) ?_ ?_
    · cases op <;> simp [recordRef, hlen]
    · intro m
      cases op with
      | Acquire raw =>
        simp only [recordRef, opOf, Join.record, Finset.mem_insert]
        by_cases hm : m.val = raw.val
        · rw [hm, List.getElem?_set_self (by rw [hlen]; exact hop)]
          simp [Fin.ext_iff, hm]
        · rw [List.getElem?_set_ne (Ne.symm hm), hH m]
          simp [Fin.ext_iff, hm]
      | Release raw =>
        simp only [recordRef, opOf, Join.record, Finset.mem_erase]
        by_cases hm : m.val = raw.val
        · rw [hm, List.getElem?_set_self (by rw [hlen]; exact hop)]
          simp [Fin.ext_iff, hm]
        · rw [List.getElem?_set_ne (Ne.symm hm), hH m]
          simp [Fin.ext_iff, hm]
      | Join target => exact hH m

private theorem take_pmap {α β : Type*} {P : α → Prop} (f : ∀ a, P a → β)
    (u : List α) (hu : ∀ a ∈ u, P a) (k : ℕ) :
    (u.pmap f hu).take k =
      (u.take k).pmap f (fun a ha => hu a (List.mem_of_mem_take ha)) := by
  induction u generalizing k with
  | nil => simp
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.pmap_cons, List.take_succ_cons]
      rw [ih]

/-- Stored positions preserve the exact preceding held prefix. -/
theorem heldAfter_take_iff (hv : Valid p) (i : Thread p) (k : ℕ) (l : Lock p) :
    (heldAfter p.locks.val (p.threads.val[i.val].val.take k))[l.val]? = some true ↔
      l ∈ Join.held ((program p hv i).take k) := by
  unfold program
  rw [take_pmap]
  exact heldAfter_iff p _ _ l

private theorem projected_occurrence (hv : Valid p) (i : Thread p) (k : ℕ)
    (op : Join.Op (Lock p) (Thread p)) (h : (program p hv i)[k]? = some op) :
    ∃ raw hr, p.threads.val[i.val].val[k]? = some raw ∧ opOf p raw hr = op := by
  obtain ⟨hk, hop⟩ := List.getElem?_eq_some_iff.mp h
  have hkraw : k < p.threads.val[i.val].val.length := by simpa only [program_length] using hk
  refine ⟨p.threads.val[i.val].val[k],
    hv.ranged _ (List.getElem_mem i.isLt) _ (List.getElem_mem hkraw),
    List.getElem?_eq_getElem hkraw, ?_⟩
  rw [← program_getElem p hv i k hkraw]
  exact hop

private theorem opOf_congr {a b : deadlock.join.Op} (ha : InRange p a) (hb : InRange p b)
    (h : a = b) : opOf p a ha = opOf p b hb := by
  cases h
  rfl

/-! ## Exact consuming occurrences -/

/-- A raw consuming site is exactly the same projected join site. -/
theorem consumes_iff (hv : Valid p) (target : deadlock.join.JoinTarget)
    (ht : target.val < p.threads.val.length) (i : Thread p) (k : ℕ) :
    Consumes p.threads.val target i.val k ↔
      (program p hv i)[k]? = some (.join ⟨target.val, ht⟩) := by
  constructor
  · rintro ⟨ops, hops, hop⟩
    cases Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hops)
    obtain ⟨hk, hraw⟩ := List.getElem?_eq_some_iff.mp hop
    rw [List.getElem?_eq_getElem (by rw [program_length]; exact hk),
      program_getElem p hv i k hk]
    exact congrArg some (opOf_congr p (b := .Join target) _
      (show InRange p (.Join target) from ht) hraw)
  · intro h
    obtain ⟨raw, hr, hop, hraw⟩ := projected_occurrence p hv i k _ h
    cases raw with
    | Acquire l => cases hraw
    | Release l => cases hraw
    | Join target' =>
      simp only [opOf, Join.Op.join.injEq, Fin.mk.injEq] at hraw
      have heq : target' = target := UScalar.eq_of_val_eq hraw
      subst target'
      exact ⟨_, List.getElem?_eq_getElem i.isLt, hop⟩

/-! ## Release and balance policies -/

/-- Successful validation admits every projected release with a held mutex. -/
theorem wellFormed_wf (hv : Valid p)
    (h : ThreadsWF p.locks.val p.threads.val.length p.threads.val p.threads.val.length) :
    Join.WF (program p hv) := by
  intro i u l v hword
  have hop : (program p hv i)[u.length]? = some (.release l) := by
    rw [hword]
    simp
  obtain ⟨raw, hr, hraw, heq⟩ := projected_occurrence p hv i u.length _ hop
  cases raw with
  | Acquire lock => cases heq
  | Join target => cases heq
  | Release lock =>
    simp only [opOf, Join.Op.release.injEq] at heq
    have hk := (List.getElem?_eq_some_iff.mp hraw).1
    have hwf := (h i.val i.isLt _ (List.getElem?_eq_getElem i.isLt)).2 u.length hk
    have hheld := (Kripke.Join.wellFormedAt_release hwf hraw).2
    have hval : lock.val = l.val := congrArg Fin.val heq
    rw [hval] at hheld
    have hprefix := (heldAfter_take_iff p hv i u.length l).mp hheld
    simpa [hword] using hprefix

/-- The complete final bitmap is clear exactly when every projected script balances. -/
theorem released_iff (hv : Valid p) :
    Released p.locks.val p.threads.val p.threads.val.length ↔
      Join.Balanced (program p hv) := by
  constructor
  · intro h i
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have hh : (heldAfter p.locks.val p.threads.val[i.val].val)[l.val]? = some true :=
      (heldAfter_iff p _ (hv.ranged _ (List.getElem_mem i.isLt)) l).mpr hl
    have hm : true ∈ heldAfter p.locks.val p.threads.val[i.val].val :=
      List.mem_of_getElem? hh
    have hf := h i.val i.isLt _ (List.getElem?_eq_getElem i.isLt) true hm
    cases hf
  · intro h j hj ops hops b hb
    cases Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hops)
    cases b with
    | false => rfl
    | true =>
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hb
      have hl : k < p.locks.val := by simpa only [Kripke.Join.heldAfter_length] using hk
      have hh : (heldAfter p.locks.val p.threads.val[j].val)[k]? = some true :=
        (List.getElem?_eq_getElem hk).trans (congrArg some heq)
      have hm := (heldAfter_iff p _
        (hv.ranged _ (List.getElem_mem hj)) ⟨k, hl⟩).mp hh
      change (⟨k, hl⟩ : Lock p) ∈ Join.held (program p hv ⟨j, hj⟩) at hm
      rw [h] at hm
      exact False.elim (Finset.notMem_empty _ hm)

private theorem join_targets_mem {L Θ : Type*} (w : List (Join.Op L Θ)) (j : Θ) :
    j ∈ Join.join_targets w ↔ Join.Op.join j ∈ w := by
  induction w with
  | nil => simp [Join.join_targets]
  | cons op rest ih => cases op <;> simp [Join.join_targets, ih]

private theorem join_targets_pairwise {L Θ : Type*} (w : List (Join.Op L Θ)) :
    (Join.join_targets w).Nodup ↔
      w.Pairwise (fun a b => ∀ j, a = .join j → b = .join j → False) := by
  induction w with
  | nil => simp [Join.join_targets]
  | cons op rest ih =>
    cases op <;> simp [Join.join_targets, List.pairwise_cons, ih, join_targets_mem]
    intro _
    constructor
    · intro h a ha heq
      exact h (heq ▸ ha)
    · intro h ha
      exact h _ ha rfl

private theorem join_targets_nodup_iff {L Θ : Type*} (w : List (Join.Op L Θ)) :
    (Join.join_targets w).Nodup ↔
      ∀ (target : Θ) (i j : ℕ), w[i]? = some (.join target) →
        w[j]? = some (.join target) → i = j := by
  rw [join_targets_pairwise, List.pairwise_iff_getElem]
  constructor
  · intro h target i j hi hj
    obtain ⟨hil, hi⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hjl, hj⟩ := List.getElem?_eq_some_iff.mp hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact h i j hil hjl hlt target hi hj
    · exact h j i hjl hil hgt target hj hi
  · intro h i j hil hjl hlt target hi hj
    have heq := h target i j
      ((List.getElem?_eq_getElem hil).trans (congrArg some hi))
      ((List.getElem?_eq_getElem hjl).trans (congrArg some hj))
    omega

private theorem joinLinear_occurrences {L Θ : Type*} (P : Θ → List (Join.Op L Θ)) :
    Join.JoinLinear P ↔
      ∀ (target i : Θ) (k : ℕ) (j : Θ) (n : ℕ), (P i)[k]? = some (.join target) →
        (P j)[n]? = some (.join target) → i = j ∧ k = n := by
  constructor
  · rintro ⟨hn, hd⟩ target i k j n hi hj
    by_cases hij : i = j
    · subst j
      exact ⟨rfl, (join_targets_nodup_iff (P i)).mp (hn i) target k n hi hj⟩
    · exact False.elim ((List.disjoint_left.mp (hd i j hij))
        ((join_targets_mem (P i) target).mpr (List.mem_of_getElem? hi))
        ((join_targets_mem (P j) target).mpr (List.mem_of_getElem? hj)))
  · intro h
    constructor
    · intro i
      apply (join_targets_nodup_iff (P i)).mpr
      intro target k n hk hn
      exact (h target i k i n hk hn).2
    · intro i j hij
      apply List.disjoint_left.mpr
      intro target hi hj
      obtain ⟨k, hk, hek⟩ := List.getElem_of_mem ((join_targets_mem (P i) target).mp hi)
      obtain ⟨n, hn, hen⟩ := List.getElem_of_mem ((join_targets_mem (P j) target).mp hj)
      exact hij (h target i k j n
        ((List.getElem?_eq_getElem hk).trans (congrArg some hek))
        ((List.getElem?_eq_getElem hn).trans (congrArg some hen))).1

/-- Raw indexed uniqueness is exactly global one-use join syntax after projection. -/
theorem uniqueJoins_iff (hv : Valid p) :
    UniqueJoins p.threads.val ↔ Join.JoinLinear (program p hv) := by
  rw [joinLinear_occurrences]
  constructor
  · intro h target i k j n hi hj
    have ht : (enc p target).val < p.threads.val.length := by
      rw [enc_val p hv]
      exact target.isLt
    have htarget : (⟨(enc p target).val, ht⟩ : Thread p) = target :=
      Fin.ext (enc_val p hv target)
    rw [← htarget] at hi hj
    have hraw := h (enc p target) i.val k j.val n
      ((consumes_iff p hv _ ht i k).mpr hi)
      ((consumes_iff p hv _ ht j n).mpr hj)
    exact ⟨Fin.ext hraw.1, hraw.2⟩
  · intro h target i k j n hi hj
    obtain ⟨ops, hops, hop⟩ := hi
    obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.mp hops
    obtain ⟨ops', hops', hop'⟩ := hj
    obtain ⟨hjl, _⟩ := List.getElem?_eq_some_iff.mp hops'
    have ht : target.val < p.threads.val.length :=
      hv.ranged ops (List.mem_of_getElem? hops) (.Join target) (List.mem_of_getElem? hop)
    have htyped := h (⟨target.val, ht⟩ : Thread p) ⟨i, hil⟩ k ⟨j, hjl⟩ n
      ((consumes_iff p hv target ht ⟨i, hil⟩ k).mp ⟨ops, hops, hop⟩)
      ((consumes_iff p hv target ht ⟨j, hjl⟩ n).mp ⟨ops', hops', hop'⟩)
    exact ⟨congrArg Fin.val htyped.1, htyped.2⟩

/-! ## Successful construction -/

/-- Accepted construction supplies the complete generated admission evidence. -/
theorem built_of_new {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p)) : Kripke.Join.Built p :=
  (Kripke.Join.new_accepted hnew).2.2

/-- Every accepted executable program projects to a well-formed mathematical script. -/
theorem validate_wf {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p)) :
    Join.WF (program p (built_of_new p hnew).valid) :=
  wellFormed_wf p (built_of_new p hnew).valid (built_of_new p hnew).wellFormed

/-- Balance metadata is exact; leaked scripts remain admitted by the constructor. -/
theorem balanced_iff {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p)) :
    p.balance = .Balanced ↔ Join.Balanced (program p (built_of_new p hnew).valid) :=
  (built_of_new p hnew).balanced.trans (released_iff p (built_of_new p hnew).valid)

/-- Linearity metadata is exact; repeated and competing consumers remain admitted. -/
theorem joinLinear_iff {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p)) :
    p.join_linearity = .Linear ↔ Join.JoinLinear (program p (built_of_new p hnew).valid) :=
  (built_of_new p hnew).joinLinear.trans (uniqueJoins_iff p (built_of_new p hnew).valid)

end Minerva.Verification.KripkeJoinAdmission

/-- info: 'Minerva.Verification.KripkeJoinAdmission.heldAfter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.heldAfter_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.heldAfter_take_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.heldAfter_take_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.consumes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.consumes_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.wellFormed_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.wellFormed_wf

/-- info: 'Minerva.Verification.KripkeJoinAdmission.released_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.released_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.uniqueJoins_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.uniqueJoins_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.built_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.built_of_new

/-- info: 'Minerva.Verification.KripkeJoinAdmission.validate_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.validate_wf

/-- info: 'Minerva.Verification.KripkeJoinAdmission.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.balanced_iff

/-- info: 'Minerva.Verification.KripkeJoinAdmission.joinLinear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinAdmission.joinLinear_iff

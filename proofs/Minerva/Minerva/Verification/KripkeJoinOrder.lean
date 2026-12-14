import Kripke.JoinOrder
import Minerva.Verification.KripkeJoinAdmission
import Minerva.Process.Deadlock.JoinOrderEncoding

/-!
# Generated resource order as a finite script certificate

The actual checker ranks exactly the finite mutexes and prestarted completions
of the stored program. Successful construction and checking certify the closed
mutex/join scripts and their scoped encoding. A refusal reports a failed policy
observation; it does not assert a reachable deadlock or native lifecycle behavior.
-/

namespace Minerva.Verification.KripkeJoinOrder

open Aeneas Aeneas.Std Result
open minerva Minerva.Process Minerva.Process.Deadlock
open Minerva.Verification.KripkeJoin

variable (p : deadlock.join.Programs)

/-- Each finite resource reads its actual shaped rank slot, without a default. -/
def rank (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) : Lock p ⊕ Thread p → ℕ
  | .inl l => (mutexRanks[l.val]'(by rw [hshape.1]; exact l.isLt)).val
  | .inr i => (completionRanks[i.val]'(by rw [hshape.2]; exact i.isLt)).val

/-- The common strict order on stored mutexes and thread completions. -/
def RankLt (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) (a b : Lock p ⊕ Thread p) : Prop :=
  rank p mutexRanks completionRanks hshape a < rank p mutexRanks completionRanks hshape b

instance instIsStrictOrderRankLt (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) :
    IsStrictOrder (Lock p ⊕ Thread p) (RankLt p mutexRanks completionRanks hshape) where
  irrefl _ := Nat.lt_irrefl _
  trans _ _ _ := Nat.lt_trans

private theorem held_below_iff (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) (i : Thread p) (k : ℕ)
    (requestedRank : Std.U32) :
    (∀ j < (Kripke.Join.heldAfter p.locks.val (p.threads.val[i.val].val.take k)).length,
      Kripke.Locks.Below
        (Kripke.Join.heldAfter p.locks.val (p.threads.val[i.val].val.take k))
        mutexRanks requestedRank j) ↔
      ∀ l ∈ Join.held ((program p hv i).take k),
        rank p mutexRanks completionRanks hshape (.inl l) < requestedRank.val := by
  constructor
  · intro h l hl
    have hlt : l.val <
        (Kripke.Join.heldAfter p.locks.val (p.threads.val[i.val].val.take k)).length := by
      rw [Kripke.Join.heldAfter_length]
      exact l.isLt
    obtain ⟨r, hr, hless⟩ := h l.val hlt
      ((KripkeJoinAdmission.heldAfter_take_iff p hv i k l).mpr hl)
    have hslot : mutexRanks[l.val]? = some
        (mutexRanks[l.val]'(by rw [hshape.1]; exact l.isLt)) :=
      List.getElem?_eq_getElem _
    cases Option.some.inj (hslot.symm.trans hr)
    exact hless
  · intro h j hj hheld
    have hlock : j < p.locks.val := by
      simpa only [Kripke.Join.heldAfter_length] using hj
    have hrank : j < mutexRanks.length := by rw [hshape.1]; exact hlock
    refine ⟨mutexRanks[j], List.getElem?_eq_getElem hrank, ?_⟩
    exact h ⟨j, hlock⟩ ((KripkeJoinAdmission.heldAfter_take_iff p hv i k ⟨j, hlock⟩).mp hheld)

private theorem requestOk_iff (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) (i : Thread p) (k : ℕ)
    (requested : Kripke.Join.Order.Resource) (resource : Lock p ⊕ Thread p) (requestedRank : Std.U32)
    (hslot : Kripke.Join.Order.rankFor mutexRanks completionRanks requested = some requestedRank)
    (hrank : rank p mutexRanks completionRanks hshape resource = requestedRank.val) :
    Kripke.Join.Order.RequestOk mutexRanks completionRanks i.val
      (Kripke.Join.heldAfter p.locks.val (p.threads.val[i.val].val.take k)) requested ↔
      RankLt p mutexRanks completionRanks hshape (.inr i) resource ∧
        ∀ l ∈ Join.held ((program p hv i).take k),
          RankLt p mutexRanks completionRanks hshape (.inl l) resource := by
  have hown : i.val < completionRanks.length := by rw [hshape.2]; exact i.isLt
  constructor
  · rintro ⟨own, r, hownslot, hrslot, hless, hheld⟩
    cases Option.some.inj ((List.getElem?_eq_getElem hown).symm.trans hownslot)
    cases Option.some.inj (hslot.symm.trans hrslot)
    refine ⟨?_, ?_⟩
    · change rank p mutexRanks completionRanks hshape (.inr i) <
        rank p mutexRanks completionRanks hshape resource
      rw [hrank]
      exact hless
    · intro l hl
      have h := (held_below_iff p hv mutexRanks completionRanks hshape i k requestedRank).mp
        hheld l hl
      simpa only [RankLt, hrank] using h
  · rintro ⟨hless, hheld⟩
    refine ⟨completionRanks[i.val], requestedRank,
      List.getElem?_eq_getElem hown, hslot, ?_, ?_⟩
    · change rank p mutexRanks completionRanks hshape (.inr i) <
        rank p mutexRanks completionRanks hshape resource at hless
      rw [hrank] at hless
      exact hless
    · apply (held_below_iff p hv mutexRanks completionRanks hshape i k requestedRank).mpr
      intro l hl
      simpa only [RankLt, hrank] using hheld l hl

private theorem opOk_iff (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) (i : Thread p) (k : ℕ)
    (raw : deadlock.join.Op) (hr : Kripke.Join.InRange p raw) :
    Kripke.Join.Order.OpOk mutexRanks completionRanks i.val
      (Kripke.Join.heldAfter p.locks.val (p.threads.val[i.val].val.take k)) raw ↔
      Join.Order.requestOk (RankLt p mutexRanks completionRanks hshape) i
        (Join.held ((program p hv i).take k)) (opOf p raw hr) := by
  cases raw with
  | Acquire l =>
    have hl : l.val < mutexRanks.length := by rw [hshape.1]; exact hr
    have h := requestOk_iff p hv mutexRanks completionRanks hshape i k (.Mutex l)
      (.inl ⟨l.val, hr⟩) mutexRanks[l.val]
      (List.getElem?_eq_getElem hl) rfl
    simpa only [Kripke.Join.Order.OpOk, Kripke.Join.Order.requestFor, Option.some.injEq, forall_eq',
      opOf, Join.Order.requestOk, Join.Order.request] using h
  | Release l => simp [Kripke.Join.Order.OpOk, Kripke.Join.Order.requestFor, opOf, Join.Order.requestOk, Join.Order.request]
  | Join j =>
    have hj : j.val < completionRanks.length := by rw [hshape.2]; exact hr
    have h := requestOk_iff p hv mutexRanks completionRanks hshape i k (.Completion j)
      (.inr ⟨j.val, hr⟩) completionRanks[j.val]
      (List.getElem?_eq_getElem hj) rfl
    simpa only [Kripke.Join.Order.OpOk, Kripke.Join.Order.requestFor, Option.some.injEq, forall_eq',
      opOf, Join.Order.requestOk, Join.Order.request] using h

private theorem indexed_resourceOrdered_iff {L Θ : Type*} [DecidableEq L]
    (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop) (P : Θ → List (Join.Op L Θ)) :
    Join.Order.ResourceOrdered lt P ↔
      ∀ i k (hk : k < (P i).length),
        Join.Order.requestOk lt i (Join.held ((P i).take k)) (P i)[k] := by
  constructor
  · intro h i k hk
    apply h i ((P i).take k) (P i)[k] ((P i).drop (k + 1))
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  · intro h i u op v hword
    have hk : u.length < (P i).length := by rw [hword]; simp
    have ht : (P i).take u.length = u := by rw [hword]; simp
    have hop : (P i)[u.length] = op := by simp [hword]
    simpa only [ht, hop] using h i u.length hk

/-- Every generated prefix inequality is exactly the finite resource-order law. -/
theorem ordered_iff (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : List Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks completionRanks) :
    Kripke.Join.Order.Ordered p mutexRanks completionRanks ↔
      Join.Order.ResourceOrdered (RankLt p mutexRanks completionRanks hshape) (program p hv) := by
  rw [indexed_resourceOrdered_iff]
  constructor
  · intro h i k hk
    have hkraw : k < p.threads.val[i.val].val.length := by
      simpa only [program_length] using hk
    have hr := hv.ranged _ (List.getElem_mem i.isLt) _ (List.getElem_mem hkraw)
    have hraw := h i.val p.threads.val[i.val] (List.getElem?_eq_getElem i.isLt) k hkraw
      p.threads.val[i.val].val[k] (List.getElem?_eq_getElem hkraw)
    rw [program_getElem p hv i k hkraw]
    exact (opOk_iff p hv mutexRanks completionRanks hshape i k _ hr).mp hraw
  · intro h thread ops hops k hk raw hraw
    obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hops
    subst ops
    obtain ⟨hk', heq⟩ := List.getElem?_eq_some_iff.mp hraw
    subst raw
    let i : Thread p := ⟨thread, hi⟩
    have htyped := h i k (by rw [program_length]; exact hk)
    rw [program_getElem p hv i k hk] at htyped
    exact (opOk_iff p hv mutexRanks completionRanks hshape i k _ _).mpr htyped

/-- Successful construction and the actual order checker certify the finite scripts. -/
theorem ordered_deadlockFree {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (mutexRanks completionRanks : Slice Std.U32)
    (horder : deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Ok ())) :
    DeadlockFree Join.system Join.Final
      (Join.root (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) := by
  have h := (Kripke.Join.Order.check_order_success_iff p mutexRanks completionRanks
    (KripkeJoinAdmission.built_of_new p hnew).valid).mp horder
  exact Join.Order.deadlockFree_of_resourceOrdered
    (RankLt p mutexRanks.val completionRanks.val h.1)
    (KripkeJoinAdmission.validate_wf p hnew) ((KripkeJoinAdmission.balanced_iff p hnew).mp h.2.1)
    ((KripkeJoinAdmission.joinLinear_iff p hnew).mp h.2.2.1)
    ((ordered_iff p (KripkeJoinAdmission.built_of_new p hnew).valid _ _ h.1).mp h.2.2.2)

/-- The same actual successful checks certify the closed scoped script encoding. -/
theorem ordered_scoped_deadlockFree {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)}
    (hnew : deadlock.join.Programs.new locks threads = ok (.Ok p))
    (mutexRanks completionRanks : Slice Std.U32)
    (horder : deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Ok ())) :
    DeadlockFree Scoped.system Encoding.TokensOnly
      (Scoped.expose (JoinEncoding.encode
        (program p (KripkeJoinAdmission.built_of_new p hnew).valid)) Fin.elim0) := by
  have h := (Kripke.Join.Order.check_order_success_iff p mutexRanks completionRanks
    (KripkeJoinAdmission.built_of_new p hnew).valid).mp horder
  exact Join.Order.encode_deadlockFree_of_resourceOrdered
    (RankLt p mutexRanks.val completionRanks.val h.1)
    (KripkeJoinAdmission.validate_wf p hnew) ((KripkeJoinAdmission.balanced_iff p hnew).mp h.2.1)
    ((KripkeJoinAdmission.joinLinear_iff p hnew).mp h.2.2.1)
    ((ordered_iff p (KripkeJoinAdmission.built_of_new p hnew).valid _ _ h.1).mp h.2.2.2)

/-- An actual error retains exact header precedence and the first failed request. -/
theorem order_refusal_sound (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : Slice Std.U32) (e : Kripke.Join.Order.OrderRefusal)
    (hrefusal : deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Err e)) :
    Kripke.Join.Order.Refusal p mutexRanks.val completionRanks.val e := by
  obtain ⟨r, hr, _, hread⟩ := Kripke.Join.Order.check_order_spec p mutexRanks completionRanks hv
  exact hread e (ok.inj (hr.symm.trans hrefusal))

private theorem request_refusal_not_ordered (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : Slice Std.U32)
    (hshape : Kripke.Join.Order.RankShape p mutexRanks.val completionRanks.val)
    (hbalance : p.balance = .Balanced) (hlinear : p.join_linearity = .Linear)
    (e : Kripke.Join.Order.OrderRefusal)
    (hrefusal : deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Err e)) :
    ¬Join.Order.ResourceOrdered (RankLt p mutexRanks.val completionRanks.val hshape)
      (program p hv) := by
  intro h
  have hsuccess := (Kripke.Join.Order.check_order_success_iff p mutexRanks completionRanks hv).mpr
    ⟨hshape, hbalance, hlinear, (ordered_iff p hv _ _ hshape).mpr h⟩
  cases ok.inj (hsuccess.symm.trans hrefusal)

/-- A completion refusal locates the stored request and its failed rank inequality.
It disproves this rank certificate, without asserting a reachable deadlock. -/
theorem completion_order_failure (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : Slice Std.U32) {site : deadlock.Site}
    {requested : Kripke.Join.Order.Resource}
    (hrefusal : deadlock.join.order.check_order p mutexRanks completionRanks =
      ok (.Err (.CompletionOrder site requested))) :
    ∃ hshape : Kripke.Join.Order.RankShape p mutexRanks.val completionRanks.val,
      ¬Join.Order.ResourceOrdered (RankLt p mutexRanks.val completionRanks.val hshape)
        (program p hv) ∧
      ∃ ops, p.threads.val[site.thread.val]? = some ops ∧
        site.position.val < ops.val.length ∧
        ∃ op own requestedRank, ops.val[site.position.val]? = some op ∧
          Kripke.Join.Order.requestFor op = some requested ∧
          completionRanks.val[site.thread.val]? = some own ∧
          Kripke.Join.Order.rankFor mutexRanks.val completionRanks.val requested =
            some requestedRank ∧ requestedRank.val ≤ own.val := by
  have h := order_refusal_sound p hv mutexRanks completionRanks _ hrefusal
  obtain ⟨thread, _, _, ops, hops, k, hk, _, hat⟩ := h.2.2.2
  obtain ⟨ht, hp, op, own, r, hop, hrequest, hown, hrank, hge⟩ :=
    Kripke.Join.Order.completion_order_read hat
  refine ⟨h.1, request_refusal_not_ordered p hv mutexRanks completionRanks h.1 h.2.1
    h.2.2.1 _ hrefusal, ops, ?_, ?_, op, own, r, ?_, hrequest, ?_, hrank, hge⟩
  · simpa only [ht] using hops
  · simpa only [hp] using hk
  · simpa only [hp] using hop
  · simpa only [ht] using hown

/-- A held refusal reads a true mutex from the exact preceding bitmap, with its
actual failing rank and every lower mutex index passing. It disproves this rank
certificate, without asserting a reachable deadlock. -/
theorem held_order_failure (hv : Kripke.Join.Valid p)
    (mutexRanks completionRanks : Slice Std.U32) {site : deadlock.Site}
    {held : deadlock.LockId} {requested : Kripke.Join.Order.Resource}
    (hrefusal : deadlock.join.order.check_order p mutexRanks completionRanks =
      ok (.Err (.HeldOrder site held requested))) :
    ∃ hshape : Kripke.Join.Order.RankShape p mutexRanks.val completionRanks.val,
      ¬Join.Order.ResourceOrdered (RankLt p mutexRanks.val completionRanks.val hshape)
        (program p hv) ∧
      ∃ ops, p.threads.val[site.thread.val]? = some ops ∧
        site.position.val < ops.val.length ∧
        ∃ op own requestedRank heldRank, ops.val[site.position.val]? = some op ∧
          Kripke.Join.Order.requestFor op = some requested ∧
          completionRanks.val[site.thread.val]? = some own ∧
          Kripke.Join.Order.rankFor mutexRanks.val completionRanks.val requested =
            some requestedRank ∧ own.val < requestedRank.val ∧
          held.val < p.locks.val ∧
          (Kripke.Join.heldAfter p.locks.val (ops.val.take site.position.val))[held.val]? =
            some true ∧ mutexRanks.val[held.val]? = some heldRank ∧
          requestedRank.val ≤ heldRank.val ∧
          ∀ j < held.val, Kripke.Locks.Below
            (Kripke.Join.heldAfter p.locks.val (ops.val.take site.position.val))
            mutexRanks.val requestedRank j := by
  have h := order_refusal_sound p hv mutexRanks completionRanks _ hrefusal
  obtain ⟨thread, _, _, ops, hops, k, hk, _, hat⟩ := h.2.2.2
  obtain ⟨ht, hp, op, own, r, heldRank, hop, hrequest, hown, hrank, hless,
    hlock, hheld, hheldRank, hge, hleast⟩ := Kripke.Join.Order.held_order_read h.1 hat
  refine ⟨h.1, request_refusal_not_ordered p hv mutexRanks completionRanks h.1 h.2.1
    h.2.2.1 _ hrefusal, ops, ?_, ?_, op, own, r, heldRank, ?_, hrequest, ?_,
    hrank, hless, hlock, ?_, hheldRank, hge, ?_⟩
  · simpa only [ht] using hops
  · simpa only [hp] using hk
  · simpa only [hp] using hop
  · simpa only [ht] using hown
  · simpa only [hp] using hheld
  · simpa only [hp] using hleast

end Minerva.Verification.KripkeJoinOrder

/-- info: 'Minerva.Verification.KripkeJoinOrder.instIsStrictOrderRankLt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.instIsStrictOrderRankLt

/-- info: 'Minerva.Verification.KripkeJoinOrder.ordered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.ordered_iff

/-- info: 'Minerva.Verification.KripkeJoinOrder.ordered_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.ordered_deadlockFree

/-- info: 'Minerva.Verification.KripkeJoinOrder.ordered_scoped_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.ordered_scoped_deadlockFree

/-- info: 'Minerva.Verification.KripkeJoinOrder.order_refusal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.order_refusal_sound

/-- info: 'Minerva.Verification.KripkeJoinOrder.completion_order_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.completion_order_failure

/-- info: 'Minerva.Verification.KripkeJoinOrder.held_order_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoinOrder.held_order_failure

import Kripke.JoinAdmission

/-!
The generated mixed resource-order checker, over its actual Rust carriers and
prefix bitmap. Its accepted result is equivalent to both rank dimensions,
recorded balance and linearity, and strict completion/held-mutex inequalities.
Refusals retain header precedence, the first operation, and the least held
mutex mismatch. Native lifecycle and process interpretations belong elsewhere.
-/

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open Kripke.Locks (Below below_at_spec lock_index_eq from_u16_val thread_at_eq)

namespace Kripke.Join.Order

abbrev Resource := deadlock.join.order.Resource
abbrev OrderRefusal := deadlock.join.order.OrderRefusal

/-- There is exactly one rank for each stored mutex and prestarted completion. -/
def RankShape (p : deadlock.join.Programs) (mutexRanks completionRanks : List Std.U32) : Prop :=
  mutexRanks.length = p.locks.val ∧ completionRanks.length = p.threads.val.length

/-- A requested resource's actual rank-table slot, with no default value. -/
def rankFor (mutexRanks completionRanks : List Std.U32) : Resource → Option Std.U32
  | .Mutex l => mutexRanks[l.val]?
  | .Completion t => completionRanks[t.val]?

/-- Releases do not request a resource. -/
def requestFor : deadlock.join.Op → Option Resource
  | .Acquire l => some (.Mutex l)
  | .Release _ => none
  | .Join t => some (.Completion t)

/-- One request exceeds the caller's completion and every true held-mutex slot. -/
def RequestOk (mutexRanks completionRanks : List Std.U32) (thread : ℕ)
    (held : List Bool) (requested : Resource) : Prop :=
  ∃ own rank, completionRanks[thread]? = some own ∧
    rankFor mutexRanks completionRanks requested = some rank ∧ own.val < rank.val ∧
      ∀ j < held.length, Below held mutexRanks rank j

/-- The release case is vacuous; acquire and join obey `RequestOk`. -/
def OpOk (mutexRanks completionRanks : List Std.U32) (thread : ℕ)
    (held : List Bool) (op : deadlock.join.Op) : Prop :=
  ∀ requested, requestFor op = some requested →
    RequestOk mutexRanks completionRanks thread held requested

/-- The rank condition uses precisely the held bitmap before operation `k`. -/
def OrderedAt (mutexRanks completionRanks : List Std.U32) (locks thread : ℕ)
    (ops : List deadlock.join.Op) (k : ℕ) : Prop :=
  ∀ op, ops[k]? = some op →
    OpOk mutexRanks completionRanks thread (heldAfter locks (ops.take k)) op

/-- All positions of every actual stored script obey the mixed rank condition. -/
def Ordered (p : deadlock.join.Programs) (mutexRanks completionRanks : List Std.U32) : Prop :=
  ∀ thread ops, p.threads.val[thread]? = some ops → ∀ k < ops.val.length,
    OrderedAt mutexRanks completionRanks p.locks.val thread ops.val k

/-- Both observations required by the checker, together with exact rank policy. -/
def Accepted (p : deadlock.join.Programs) (mutexRanks completionRanks : List Std.U32) : Prop :=
  RankShape p mutexRanks completionRanks ∧ p.balance = .Balanced ∧
    p.join_linearity = .Linear ∧ Ordered p mutexRanks completionRanks

/-- A completion failure precedes all held comparisons. A held failure has a
passing completion comparison and no smaller held mismatch. -/
def RequestRefusal (mutexRanks completionRanks : List Std.U32) (site : deadlock.Site)
    (held : List Bool) (requested : Resource) (e : OrderRefusal) : Prop :=
  (e = .CompletionOrder site requested ∧ ∃ own rank,
    completionRanks[site.thread.val]? = some own ∧
    rankFor mutexRanks completionRanks requested = some rank ∧ ¬own.val < rank.val) ∨
  ∃ l, e = .HeldOrder site l requested ∧ ∃ own rank,
    completionRanks[site.thread.val]? = some own ∧
    rankFor mutexRanks completionRanks requested = some rank ∧ own.val < rank.val ∧
    l.val < held.length ∧ ¬Below held mutexRanks rank l.val ∧
      ∀ j < l.val, Below held mutexRanks rank j

/-- A real operation and its exact site/resource, at the preceding held bitmap. -/
def AtRefusal (mutexRanks completionRanks : List Std.U32) (locks thread : ℕ)
    (ops : List deadlock.join.Op) (k : ℕ) (e : OrderRefusal) : Prop :=
  ∃ op requested site, ops[k]? = some op ∧ requestFor op = some requested ∧
    site.thread.val = thread ∧ site.position.val = k ∧
    RequestRefusal mutexRanks completionRanks site (heldAfter locks (ops.take k)) requested e

/-- The first refused operation within a script. -/
def ThreadRefusal (mutexRanks completionRanks : List Std.U32) (locks thread : ℕ)
    (ops : List deadlock.join.Op) (e : OrderRefusal) : Prop :=
  ∃ k, k < ops.length ∧
    (∀ j < k, OrderedAt mutexRanks completionRanks locks thread ops j) ∧
    AtRefusal mutexRanks completionRanks locks thread ops k e

/-- Increasing thread, then operation order determines the first refusal. -/
def FirstRefusal (p : deadlock.join.Programs) (mutexRanks completionRanks : List Std.U32)
    (e : OrderRefusal) : Prop :=
  ∃ thread, thread < p.threads.val.length ∧
    (∀ j < thread, ∀ ops, p.threads.val[j]? = some ops → ∀ k < ops.val.length,
      OrderedAt mutexRanks completionRanks p.locks.val j ops.val k) ∧
    ∃ ops, p.threads.val[thread]? = some ops ∧
      ThreadRefusal mutexRanks completionRanks p.locks.val thread ops.val e

/-- Exact header values and precedence; request failures occur after both
dimensions and both metadata checks, at the first actual failing operation. -/
def Refusal (p : deadlock.join.Programs) (mutexRanks completionRanks : List Std.U32) :
    OrderRefusal → Prop
  | .MutexRankCount expected found => expected.val = p.locks.val ∧
      found.val = mutexRanks.length ∧ mutexRanks.length ≠ p.locks.val
  | .CompletionRankCount expected found => mutexRanks.length = p.locks.val ∧
      expected.val = p.threads.val.length ∧ found.val = completionRanks.length ∧
      completionRanks.length ≠ p.threads.val.length
  | .Leaks thread lock => RankShape p mutexRanks completionRanks ∧
      p.balance = .Leaks thread lock
  | .Nonlinear target first second => RankShape p mutexRanks completionRanks ∧
      p.balance = .Balanced ∧ p.join_linearity = .Conflict target first second
  | .CompletionOrder site requested => RankShape p mutexRanks completionRanks ∧
      p.balance = .Balanced ∧ p.join_linearity = .Linear ∧
      FirstRefusal p mutexRanks completionRanks
        (.CompletionOrder site requested)
  | .HeldOrder site held requested => RankShape p mutexRanks completionRanks ∧
      p.balance = .Balanced ∧ p.join_linearity = .Linear ∧
      FirstRefusal p mutexRanks completionRanks (.HeldOrder site held requested)

private theorem cast_u8_val (u : Std.Usize) (hu : u.val < 256) :
    (UScalar.cast .U8 u).val = u.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simpa using hu

private theorem cast_u16_val (u : Std.Usize) (hu : u.val < 65536) :
    (UScalar.cast .U16 u).val = u.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simpa using hu

private theorem rank_at_eq (ranks : Slice Std.U32) (i : Std.Usize) :
    deadlock.rank_at ranks i = ok ranks.val[i.val]? := by
  unfold deadlock.rank_at
  simp only [core.slice.Slice.get, bind_tc_ok]
  cases ranks.val[i.val]? <;> rfl

/-- The shared held-rank scan returns precisely its least failed index. The
bound ensures the reported `u16` mutex retains that actual index. -/
theorem first_unranked_min_spec (held : Slice Bool) (ranks : Slice Std.U32)
    (requested : Std.U32) (hsmall : held.val.length ≤ 65536) :
    ∃ o, deadlock.first_unranked held ranks requested = ok o ∧
      match o with
      | none => ∀ j < held.val.length, Below held.val ranks.val requested j
      | some l => l.val < held.val.length ∧ ¬Below held.val ranks.val requested l.val ∧
          ∀ j < l.val, Below held.val ranks.val requested j := by
  unfold deadlock.first_unranked deadlock.first_unranked_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ held.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, Below held.val ranks.val requested j
      | some l => l.val < held.val.length ∧ ¬Below held.val ranks.val requested l.val ∧
          ∀ j < l.val, Below held.val ranks.val requested j)
    (measure := fun q => held.val.length + 1 - q.1.val - (if q.2.isSome then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfound⟩
    dsimp only at hle hfound ⊢
    rw [deadlock.first_unranked_loop.body]
    cases found with
    | some l =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        spec_ok]
      exact hfound
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      by_cases hlt : index.val < held.val.length
      · have hn : index < Slice.len held := by simpa [Slice.len] using hlt
        obtain ⟨b, hb, hbiff⟩ := below_at_spec held ranks index requested
        obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : index1.val = index.val + 1 := by simpa using hv
        simp only [hn, if_true, hb, bind_tc_ok]
        cases b with
        | true =>
          simp only [if_true, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, fun j hj => ?_⟩, ?_⟩
          · rcases Nat.lt_or_ge j index.val with h | h
            · exact hfound j h
            · have : j = index.val := by omega
              subst this
              exact hbiff.mp rfl
          · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            omega
        | false =>
          simp only [Bool.false_eq_true, if_false, deadlock.lock_at, lift, bind_tc_ok, hi1,
            spec_ok]
          have hc : (UScalar.cast .U16 index).val = index.val := cast_u16_val index (by omega)
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, ?_⟩, ?_⟩
          · simpa only [hc] using And.intro hlt
              (And.intro (fun h => by simpa using hbiff.mpr h) hfound)
          · simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true,
              if_false]
            omega
      · have hn : ¬index < Slice.len held := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        exact fun j hj => hfound j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

private def ResourceInRange (p : deadlock.join.Programs) : Resource → Prop
  | .Mutex l => l.val < p.locks.val
  | .Completion t => t.val < p.threads.val.length

private theorem requested_rank_spec (p : deadlock.join.Programs)
    (mutexRanks completionRanks : Slice Std.U32) (requested : Resource)
    (hshape : RankShape p mutexRanks.val completionRanks.val)
    (hrange : ResourceInRange p requested) :
    ∃ rank, deadlock.join.order.requested_rank p mutexRanks completionRanks requested =
      ok (.Ok rank) ∧ rankFor mutexRanks.val completionRanks.val requested = some rank := by
  cases requested with
  | Mutex l =>
    have hl : l.val < mutexRanks.val.length := by rw [hshape.1]; exact hrange
    refine ⟨mutexRanks.val[l.val], ?_, List.getElem?_eq_getElem hl⟩
    simp only [deadlock.join.order.requested_rank, lock_index_eq, rank_at_eq, bind_tc_ok,
      from_u16_val, List.getElem?_eq_getElem hl]
  | Completion t =>
    have ht : t.val < completionRanks.val.length := by rw [hshape.2]; exact hrange
    refine ⟨completionRanks.val[t.val], ?_, List.getElem?_eq_getElem ht⟩
    simp only [deadlock.join.order.requested_rank, target_index_eq, rank_at_eq, bind_tc_ok,
      from_u8_val, List.getElem?_eq_getElem ht]

/-- On shaped tables and in-range caller/request, the actual request checker
returns normally, with the passing inequalities or its precise local failure. -/
theorem check_request_spec (p : deadlock.join.Programs) (site : deadlock.Site)
    (held : Slice Bool) (requested : Resource) (mutexRanks completionRanks : Slice Std.U32)
    (hshape : RankShape p mutexRanks.val completionRanks.val)
    (hthread : site.thread.val < p.threads.val.length)
    (hrange : match requested with
      | .Mutex l => l.val < p.locks.val
      | .Completion t => t.val < p.threads.val.length)
    (hsmall : held.val.length ≤ 65536) :
    ∃ r, deadlock.join.order.check_request p site held requested mutexRanks completionRanks =
      ok r ∧ match r with
      | .Ok () => RequestOk mutexRanks.val completionRanks.val site.thread.val held.val requested
      | .Err e => RequestRefusal mutexRanks.val completionRanks.val site held.val requested e := by
  obtain ⟨rank, hrank, hslot⟩ := requested_rank_spec p mutexRanks completionRanks requested
    hshape hrange
  have ht : site.thread.val < completionRanks.val.length := by rw [hshape.2]; exact hthread
  let own := completionRanks.val[site.thread.val]
  have hown : completionRanks.val[site.thread.val]? = some own :=
    List.getElem?_eq_getElem ht
  simp only [deadlock.join.order.check_request, hrank, bind_tc_ok, deadlock.ThreadId.index,
    rank_at_eq, from_u8_val, hown]
  by_cases hge : own ≥ rank
  · simp only [hge, if_true]
    refine ⟨_, rfl, Or.inl ⟨rfl, own, rank, hown, hslot, ?_⟩⟩
    simpa using hge
  · simp only [hge, if_false]
    have hlt : own.val < rank.val := by simpa using (lt_of_not_ge hge)
    obtain ⟨o, ho, hpost⟩ := first_unranked_min_spec held mutexRanks rank hsmall
    simp only [ho, bind_tc_ok]
    cases o with
    | none => exact ⟨_, rfl, own, rank, hown, hslot, hlt, hpost⟩
    | some l => exact ⟨_, rfl, Or.inr ⟨l, rfl, own, rank, hown, hslot, hlt, hpost⟩⟩

/-- The actual operation checker treats releases as vacuous and preserves the
exact requested resource on acquire/join failures. -/
theorem check_op_spec (p : deadlock.join.Programs) (site : deadlock.Site)
    (held : Slice Bool) (op : deadlock.join.Op) (mutexRanks completionRanks : Slice Std.U32)
    (hshape : RankShape p mutexRanks.val completionRanks.val)
    (hthread : site.thread.val < p.threads.val.length) (hrange : InRange p op)
    (hsmall : held.val.length ≤ 65536) :
    ∃ r, deadlock.join.order.check_op p site held op mutexRanks completionRanks = ok r ∧
      match r with
      | .Ok () => OpOk mutexRanks.val completionRanks.val site.thread.val held.val op
      | .Err e => ∃ requested, requestFor op = some requested ∧
          RequestRefusal mutexRanks.val completionRanks.val site held.val requested e := by
  cases op with
  | Release l => exact ⟨_, rfl, fun requested h => by cases h⟩
  | Acquire l =>
    obtain ⟨r, hr, hpost⟩ := check_request_spec p site held (.Mutex l) mutexRanks completionRanks
      hshape hthread hrange hsmall
    refine ⟨r, hr, ?_⟩
    cases r with
    | Ok u =>
      cases u
      intro requested h
      cases Option.some.inj h
      exact hpost
    | Err e => exact ⟨_, rfl, hpost⟩
  | Join t =>
    obtain ⟨r, hr, hpost⟩ := check_request_spec p site held (.Completion t) mutexRanks
      completionRanks hshape hthread hrange hsmall
    refine ⟨r, hr, ?_⟩
    cases r with
    | Ok u =>
      cases u
      intro requested h
      cases Option.some.inj h
      exact hpost
    | Err e => exact ⟨_, rfl, hpost⟩

private theorem requestRefusal_not_ok {mutexRanks completionRanks : List Std.U32}
    {site : deadlock.Site} {held : List Bool} {requested : Resource} {e : OrderRefusal}
    (h : RequestRefusal mutexRanks completionRanks site held requested e) :
    ¬RequestOk mutexRanks completionRanks site.thread.val held requested := by
  rintro ⟨own', rank', hown', hrank', hlt', hbelow⟩
  rcases h with ⟨_, own, rank, hown, hrank, hbad⟩ |
    ⟨l, _, own, rank, hown, hrank, _, hbound, hbad, _⟩
  · cases Option.some.inj (hown.symm.trans hown')
    cases Option.some.inj (hrank.symm.trans hrank')
    exact hbad hlt'
  · cases Option.some.inj (hown.symm.trans hown')
    cases Option.some.inj (hrank.symm.trans hrank')
    exact hbad (hbelow l.val hbound)

private theorem atRefusal_not_ordered {mutexRanks completionRanks : List Std.U32}
    {locks thread k : ℕ} {ops : List deadlock.join.Op} {e : OrderRefusal}
    (h : AtRefusal mutexRanks completionRanks locks thread ops k e) :
    ¬OrderedAt mutexRanks completionRanks locks thread ops k := by
  obtain ⟨op, requested, site, hop, hrequest, ht, _, hfault⟩ := h
  intro hord
  apply requestRefusal_not_ok hfault
  rw [ht]
  exact hord op hop requested hrequest

private theorem firstRefusal_not_ordered {p : deadlock.join.Programs}
    {mutexRanks completionRanks : List Std.U32} {e : OrderRefusal}
    (h : FirstRefusal p mutexRanks completionRanks e) : ¬Ordered p mutexRanks completionRanks := by
  obtain ⟨thread, _, _, ops, hops, k, hk, _, hbad⟩ := h
  intro hord
  exact atRefusal_not_ordered hbad (hord thread ops hops k hk)

private theorem firstRefusal_kind {p : deadlock.join.Programs}
    {mutexRanks completionRanks : List Std.U32} {e : OrderRefusal}
    (h : FirstRefusal p mutexRanks completionRanks e) :
    (∃ site requested, e = .CompletionOrder site requested) ∨
      ∃ site held requested, e = .HeldOrder site held requested := by
  obtain ⟨_, _, _, _, _, _, _, _, op, requested, site, _, _, _, _, hfault⟩ := h
  rcases hfault with ⟨he, _⟩ | ⟨held, he, _⟩
  · exact Or.inl ⟨site, requested, he⟩
  · exact Or.inr ⟨site, held, requested, he⟩

/-- The concrete per-thread scan returns normally. A successful scan passes
every prefix, and a refusal retains all earlier passing positions. -/
theorem order_thread_spec (p : deadlock.join.Programs) (thread : deadlock.ThreadId)
    (ops : Slice deadlock.join.Op) (mutexRanks completionRanks : Slice Std.U32)
    (hshape : RankShape p mutexRanks.val completionRanks.val)
    (hthread : thread.val < p.threads.val.length) (hlocks : p.locks.val ≤ 4096)
    (hlen : ops.val.length ≤ 4096) (hrange : ∀ op ∈ ops.val, InRange p op) :
    ∃ r, deadlock.join.order.order_thread p thread ops mutexRanks completionRanks = ok r ∧
      match r with
      | .Ok () => ∀ k < ops.val.length,
          OrderedAt mutexRanks.val completionRanks.val p.locks.val thread.val ops.val k
      | .Err e => ThreadRefusal mutexRanks.val completionRanks.val p.locks.val thread.val ops.val e := by
  unfold deadlock.join.order.order_thread
  obtain ⟨initial, hi, hinit, _⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool false
      (core.convert.num.FromUsizeU16.from p.locks) rfl)
  simp only [lift, bind_tc_ok, hi]
  have hinit' : initial.val = List.replicate p.locks.val false := by
    simpa only [from_u16_val] using hinit
  have hloop : ∃ q,
      deadlock.join.order.order_thread_loop p.threads p.locks p.balance p.join_linearity
        thread ops mutexRanks completionRanks initial none 0#usize = ok q ∧
      match q with
      | none => ∀ k < ops.val.length,
          OrderedAt mutexRanks.val completionRanks.val p.locks.val thread.val ops.val k
      | some e => ThreadRefusal mutexRanks.val completionRanks.val p.locks.val thread.val ops.val e := by
    unfold deadlock.join.order.order_thread_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.2.val ≤ ops.val.length ∧
        match q.2.1 with
        | none => q.1.val = heldAfter p.locks.val (ops.val.take q.2.2.val) ∧
            ∀ k < q.2.2.val,
              OrderedAt mutexRanks.val completionRanks.val p.locks.val thread.val ops.val k
        | some e => ThreadRefusal mutexRanks.val completionRanks.val p.locks.val thread.val
            ops.val e)
      (measure := fun q => ops.val.length + 1 - q.2.2.val)
    · rintro ⟨held, failure, position⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      rw [deadlock.join.order.order_thread_loop.body]
      cases failure with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
          spec_ok]
        exact hinv
      | none =>
        obtain ⟨hheld, hpass⟩ := hinv
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : position.val < ops.val.length
        · have hn : position < Slice.len ops := by simpa [Slice.len] using hlt
          have hidx : Slice.index_usize ops position = ok ops.val[position.val] := by
            obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec ops position hlt)
            exact hr
          have hsmall : (alloc.vec.Vec.deref held).val.length ≤ 65536 := by
            change held.val.length ≤ 65536
            rw [hheld, heldAfter_length]
            omega
          have hpos : (UScalar.cast .U16 position).val = position.val :=
            cast_u16_val position (by omega)
          obtain ⟨r, hr, hpost⟩ := check_op_spec p ⟨thread, UScalar.cast .U16 position⟩
            (alloc.vec.Vec.deref held) ops.val[position.val] mutexRanks completionRanks
            hshape hthread (hrange _ (List.getElem_mem hlt)) hsmall
          obtain ⟨position1, hp1, hpv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have hpv' : position1.val = position.val + 1 := by simpa using hpv
          have hdec : ops.val.length + 1 - position1.val <
              ops.val.length + 1 - position.val := by omega
          simp only [hn, if_true, hidx, bind_tc_ok, deadlock.site_at, lift, hr]
          cases r with
          | Ok u =>
            cases u
            obtain ⟨h', hh', hh'v⟩ := record_spec (alloc.vec.Vec.deref held)
              ops.val[position.val]
            have hrec : deadlock.join.record ⟨held.val, held.property⟩ ops.val[position.val] =
                ok h' := hh'
            simp only [bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, hrec, hp1, spec_ok]
            refine ⟨⟨by show position1.val ≤ ops.val.length; omega, ?_, fun j hj => ?_⟩, hdec⟩
            · show h'.val = heldAfter p.locks.val (ops.val.take position1.val)
              rw [hpv', heldAfter_take_succ _ _ _ hlt, ← hheld]
              exact hh'v
            · rcases Nat.lt_or_ge j position.val with h | h
              · exact hpass j h
              · have : j = position.val := by omega
                subst this
                have hgood : OpOk mutexRanks.val completionRanks.val thread.val
                    (heldAfter p.locks.val (ops.val.take position.val)) ops.val[position.val] := by
                  change OpOk mutexRanks.val completionRanks.val thread.val held.val
                    ops.val[position.val] at hpost
                  rwa [hheld] at hpost
                intro op hop
                have heq : ops.val[position.val] = op :=
                  Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hop)
                rwa [← heq]
          | Err e =>
            simp only [bind_tc_ok, hp1]
            obtain ⟨requested, hrequest, hfault⟩ := hpost
            refine ⟨⟨by show position1.val ≤ ops.val.length; omega,
              position.val, hlt, hpass, ops.val[position.val], requested,
              ⟨thread, UScalar.cast .U16 position⟩, List.getElem?_eq_getElem hlt,
              hrequest, rfl, hpos, ?_⟩, hdec⟩
            simpa only [alloc.vec.Vec.deref, hheld] using hfault
        · have hn : ¬position < Slice.len ops := by simpa [Slice.len] using hlt
          simp only [hn, if_false, spec_ok]
          exact fun k hk => hpass k (by omega)
    · refine ⟨by simp, ?_, fun k hk => by simp at hk⟩
      change initial.val = List.replicate p.locks.val false
      exact hinit'
  obtain ⟨q, hq, hpost⟩ := hloop
  simp only [hq, bind_tc_ok]
  cases q with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, hpost⟩

/-- The generated family scan returns normally under stored program bounds.
Its refusal is the first in increasing thread and operation order. -/
theorem order_threads_spec (p : deadlock.join.Programs) (mutexRanks completionRanks : Slice Std.U32)
    (hvalid : Valid p) (hshape : RankShape p mutexRanks.val completionRanks.val) :
    ∃ r, deadlock.join.order.order_threads p mutexRanks completionRanks = ok r ∧
      match r with
      | .Ok () => Ordered p mutexRanks.val completionRanks.val
      | .Err e => FirstRefusal p mutexRanks.val completionRanks.val e := by
  unfold deadlock.join.order.order_threads
  have hloop : ∃ q,
      deadlock.join.order.order_threads_loop p mutexRanks completionRanks none 0#usize = ok q ∧
      match q with
      | none => Ordered p mutexRanks.val completionRanks.val
      | some e => FirstRefusal p mutexRanks.val completionRanks.val e := by
    unfold deadlock.join.order.order_threads_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.val ≤ p.threads.val.length ∧
        match q.1 with
        | none => ∀ j < q.2.val, ∀ ops, p.threads.val[j]? = some ops → ∀ k < ops.val.length,
            OrderedAt mutexRanks.val completionRanks.val p.locks.val j ops.val k
        | some e => FirstRefusal p mutexRanks.val completionRanks.val e)
      (measure := fun q => p.threads.val.length + 1 - q.2.val)
    · rintro ⟨failure, index⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      rw [deadlock.join.order.order_threads_loop.body]
      cases failure with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
          spec_ok]
        exact hinv
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : index.val < p.threads.val.length
        · have hn : index < alloc.vec.Vec.len p.threads :=
            by simpa [alloc.vec.Vec.len] using hlt
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec deadlock.join.Op)) p.threads index = ok p.threads.val[index.val] := by
            rw [alloc.vec.Vec.index_slice_index]
            obtain ⟨_, hr, rfl⟩ := spec_imp_exists
              (alloc.vec.Vec.index_usize_spec p.threads index hlt)
            exact hr
          have hops : p.threads.val[index.val]? = some p.threads.val[index.val] :=
            List.getElem?_eq_getElem hlt
          have hmem : p.threads.val[index.val] ∈ p.threads.val := List.getElem_mem hlt
          have ht : (UScalar.cast .U8 index).val = index.val :=
            cast_u8_val index (by have := hvalid.threads; omega)
          obtain ⟨r, hr, hpost⟩ := order_thread_spec p (UScalar.cast .U8 index)
            (alloc.vec.Vec.deref p.threads.val[index.val]) mutexRanks completionRanks hshape
            (by rw [ht]; exact hlt) hvalid.locks (hvalid.length _ hmem)
            (hvalid.ranged _ hmem)
          obtain ⟨index1, hi1, hiv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have hiv' : index1.val = index.val + 1 := by simpa using hiv
          have hdec : p.threads.val.length + 1 - index1.val <
              p.threads.val.length + 1 - index.val := by omega
          simp only [hn, if_true, thread_at_eq, bind_tc_ok, hidx, hr]
          cases r with
          | Ok u =>
            cases u
            simp only [bind_tc_ok, hi1, spec_ok]
            refine ⟨⟨by show index1.val ≤ p.threads.val.length; omega,
              fun j hj ops hjops k hk => ?_⟩, hdec⟩
            rcases Nat.lt_or_ge j index.val with h | h
            · exact hinv j h ops hjops k hk
            · have : j = index.val := by omega
              subst this
              cases Option.some.inj (hops.symm.trans hjops)
              simpa only [alloc.vec.Vec.deref, ht] using hpost k hk
          | Err e =>
            simp only [bind_tc_ok, hi1, spec_ok]
            refine ⟨⟨by show index1.val ≤ p.threads.val.length; omega,
              index.val, hlt, hinv, p.threads.val[index.val], hops, ?_⟩, hdec⟩
            simpa only [alloc.vec.Vec.deref, ht] using hpost
        · have hn : ¬index < alloc.vec.Vec.len p.threads :=
            by simpa [alloc.vec.Vec.len] using hlt
          simp only [hn, if_false, spec_ok]
          intro j ops hops
          exact hinv j (by have := (List.getElem?_eq_some_iff.mp hops).1; omega) ops hops
    · exact ⟨by simp, fun j hj => by simp at hj⟩
  obtain ⟨q, hq, hpost⟩ := hloop
  simp only [hq, bind_tc_ok]
  cases q with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, hpost⟩

private theorem refusal_not_accepted {p : deadlock.join.Programs}
    {mutexRanks completionRanks : List Std.U32} {e : OrderRefusal}
    (h : Refusal p mutexRanks completionRanks e) : ¬Accepted p mutexRanks completionRanks := by
  rintro ⟨hshape, hbal, hlin, hord⟩
  cases e with
  | MutexRankCount expected found => exact h.2.2 hshape.1
  | CompletionRankCount expected found => exact h.2.2.2 hshape.2
  | Leaks thread lock => rw [h.2] at hbal; cases hbal
  | Nonlinear target first second => rw [h.2.2] at hlin; cases hlin
  | CompletionOrder site requested => exact firstRefusal_not_ordered h.2.2.2 hord
  | HeldOrder site held requested => exact firstRefusal_not_ordered h.2.2.2 hord

private theorem check_order_read (p : deadlock.join.Programs)
    (mutexRanks completionRanks : Slice Std.U32) (hvalid : Valid p) :
    ∃ r, deadlock.join.order.check_order p mutexRanks completionRanks = ok r ∧
      match r with
      | .Ok () => Accepted p mutexRanks.val completionRanks.val
      | .Err e => Refusal p mutexRanks.val completionRanks.val e := by
  unfold deadlock.join.order.check_order
  simp only [lift, bind_tc_ok]
  by_cases hm : Slice.len mutexRanks = core.convert.num.FromUsizeU16.from p.locks
  · have hmutex : mutexRanks.val.length = p.locks.val := by
      simpa [Slice.len] using congrArg UScalar.val hm
    simp only [hm, bne_self_eq_false, Bool.false_eq_true, if_false]
    by_cases hc : Slice.len completionRanks = alloc.vec.Vec.len p.threads
    · have hcompletion : completionRanks.val.length = p.threads.val.length := by
        simpa [Slice.len, alloc.vec.Vec.len] using congrArg UScalar.val hc
      have hshape : RankShape p mutexRanks.val completionRanks.val := ⟨hmutex, hcompletion⟩
      simp only [hc, bne_self_eq_false, Bool.false_eq_true, if_false]
      cases hb : p.balance with
      | Leaks thread lock => exact ⟨_, rfl, hshape, hb⟩
      | Balanced =>
        cases hl : p.join_linearity with
        | Conflict target first second => exact ⟨_, rfl, hshape, hb, hl⟩
        | Linear =>
          obtain ⟨r, hr, hpost⟩ := order_threads_spec p mutexRanks completionRanks hvalid hshape
          refine ⟨r, hr, ?_⟩
          cases r with
          | Ok u => cases u; exact ⟨hshape, hb, hl, hpost⟩
          | Err e =>
            rcases firstRefusal_kind hpost with ⟨site, requested, rfl⟩ |
              ⟨site, held, requested, rfl⟩
            · exact ⟨hshape, hb, hl, hpost⟩
            · exact ⟨hshape, hb, hl, hpost⟩
    · have hne : (Slice.len completionRanks != alloc.vec.Vec.len p.threads) = true := by
        simpa using hc
      have hneq : completionRanks.val.length ≠ p.threads.val.length := by
        intro heq
        apply hc
        apply UScalar.eq_of_val_eq
        simpa [Slice.len, alloc.vec.Vec.len] using heq
      simp only [hne, if_true]
      exact ⟨_, rfl, hmutex, rfl, rfl, hneq⟩
  · have hne : (Slice.len mutexRanks != core.convert.num.FromUsizeU16.from p.locks) = true := by
      simpa using hm
    have hneq : mutexRanks.val.length ≠ p.locks.val := by
      intro heq
      apply hm
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using heq
    simp only [hne, if_true]
    exact ⟨_, rfl, by simp only [from_u16_val], rfl, hneq⟩

/-- The actual generated checker returns normally under constructor bounds and
indices. Success is equivalent to both dimensions, both recorded observations,
and every prefix rank inequality; each error has its exact raw reading. -/
theorem check_order_spec (p : deadlock.join.Programs) (mutexRanks completionRanks : Slice Std.U32)
    (hvalid : Valid p) :
    ∃ r, deadlock.join.order.check_order p mutexRanks completionRanks = ok r ∧
      (r = .Ok () ↔ Accepted p mutexRanks.val completionRanks.val) ∧
      ∀ e, r = .Err e → Refusal p mutexRanks.val completionRanks.val e := by
  obtain ⟨r, hr, hpost⟩ := check_order_read p mutexRanks completionRanks hvalid
  refine ⟨r, hr, ?_, ?_⟩
  · cases r with
    | Ok u => cases u; exact ⟨fun _ => hpost, fun _ => rfl⟩
    | Err e =>
      constructor
      · intro h; cases h
      · intro h; exact False.elim (refusal_not_accepted hpost h)
  · intro e he
    subst r
    exact hpost

/-- Direct equality formulation of the exact successful-result contract. -/
theorem check_order_success_iff (p : deadlock.join.Programs)
    (mutexRanks completionRanks : Slice Std.U32) (hvalid : Valid p) :
    deadlock.join.order.check_order p mutexRanks completionRanks = ok (.Ok ()) ↔
      Accepted p mutexRanks.val completionRanks.val := by
  obtain ⟨r, hr, hiff, _⟩ := check_order_spec p mutexRanks completionRanks hvalid
  constructor
  · intro h
    exact hiff.mp (ok.inj (hr.symm.trans h))
  · intro h
    rw [hr, hiff.mpr h]

/-- A completion-order refusal identifies an actual request whose caller's
completion rank is greater than or equal to that requested rank. -/
theorem completion_order_read {mutexRanks completionRanks : List Std.U32}
    {locks thread k : ℕ} {ops : List deadlock.join.Op} {site : deadlock.Site}
    {requested : Resource}
    (h : AtRefusal mutexRanks completionRanks locks thread ops k
      (.CompletionOrder site requested)) :
    site.thread.val = thread ∧ site.position.val = k ∧
      ∃ op own rank, ops[k]? = some op ∧ requestFor op = some requested ∧
        completionRanks[thread]? = some own ∧
        rankFor mutexRanks completionRanks requested = some rank ∧ rank.val ≤ own.val := by
  obtain ⟨op, requested', site', hop, hrequest, ht, hk, hfault⟩ := h
  rcases hfault with ⟨he, own, rank, hown, hrank, hbad⟩ | ⟨l, he, _⟩
  · obtain ⟨rfl, rfl⟩ := deadlock.join.order.OrderRefusal.CompletionOrder.inj he
    refine ⟨ht, hk, op, own, rank, hop, hrequest, ?_, hrank, by omega⟩
    rwa [ht] at hown
  · cases he

/-- On shaped tables, a held-order refusal names a true preceding-held mutex
with an actual rank at least the requested rank; all lower indices pass. -/
theorem held_order_read {p : deadlock.join.Programs}
    {mutexRanks completionRanks : List Std.U32} {thread k : ℕ}
    {ops : List deadlock.join.Op} {site : deadlock.Site} {held : deadlock.LockId}
    {requested : Resource} (hshape : RankShape p mutexRanks completionRanks)
    (h : AtRefusal mutexRanks completionRanks p.locks.val thread ops k
      (.HeldOrder site held requested)) :
    site.thread.val = thread ∧ site.position.val = k ∧
      ∃ op own rank heldRank, ops[k]? = some op ∧ requestFor op = some requested ∧
        completionRanks[thread]? = some own ∧
        rankFor mutexRanks completionRanks requested = some rank ∧ own.val < rank.val ∧
        held.val < p.locks.val ∧ (heldAfter p.locks.val (ops.take k))[held.val]? = some true ∧
        mutexRanks[held.val]? = some heldRank ∧ rank.val ≤ heldRank.val ∧
          ∀ j < held.val, Below (heldAfter p.locks.val (ops.take k)) mutexRanks rank j := by
  obtain ⟨op, requested', site', hop, hrequest, ht, hk, hfault⟩ := h
  rcases hfault with ⟨he, _⟩ |
    ⟨l, he, own, rank, hown, hrank, hcomp, hbound, hbad, hleast⟩
  · cases he
  · obtain ⟨rfl, rfl, rfl⟩ := deadlock.join.order.OrderRefusal.HeldOrder.inj he
    have hlock : held.val < p.locks.val := by simpa only [heldAfter_length] using hbound
    have hrange : held.val < mutexRanks.length := by rw [hshape.1]; exact hlock
    have htrue : (heldAfter p.locks.val (ops.take k))[held.val]? = some true := by
      by_contra hfalse
      exact hbad (fun h => False.elim (hfalse h))
    let heldRank := mutexRanks[held.val]
    have hslot : mutexRanks[held.val]? = some heldRank := List.getElem?_eq_getElem hrange
    have hge : rank.val ≤ heldRank.val := by
      by_contra hlt
      apply hbad
      intro _
      exact ⟨heldRank, hslot, by omega⟩
    refine ⟨ht, hk, op, own, rank, heldRank, hop, hrequest, ?_, hrank, hcomp,
      hlock, htrue, hslot, hge, hleast⟩
    rwa [ht] at hown

end Kripke.Join.Order

/-- info: 'Kripke.Join.Order.first_unranked_min_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.first_unranked_min_spec

/-- info: 'Kripke.Join.Order.check_request_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.check_request_spec

/-- info: 'Kripke.Join.Order.check_op_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.check_op_spec

/-- info: 'Kripke.Join.Order.order_thread_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.order_thread_spec

/-- info: 'Kripke.Join.Order.order_threads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.order_threads_spec

/-- info: 'Kripke.Join.Order.check_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.check_order_spec

/-- info: 'Kripke.Join.Order.check_order_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.check_order_success_iff

/-- info: 'Kripke.Join.Order.completion_order_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.completion_order_read

/-- info: 'Kripke.Join.Order.held_order_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Order.held_order_read

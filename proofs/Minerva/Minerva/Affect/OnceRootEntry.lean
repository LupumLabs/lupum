import Minerva.Affect.OnceEta

set_option autoImplicit false

/-!
# The root-entry law for the one-shot reference machine

The question. On the machine of `Minerva.Affect.OnceEta`, does each ordinary root have at most
one accepted entry along every run, for every variant, with force and discard counted
together? Does a guard refusal keep the permission, and does a forwarded refusal return a
survivor whose erasure is the root? The report states the law (`R:396-411`); the intake
checked it by hand on the step rules.

What the module owns.
* The counting event (`isAccepted`, `accepted_enters`): the control requests `.ord k` at either
  port, the entry is live and the port guard passes. One step consumes the permission
  (`live := false`) and starts the selected body under a call frame (`enter`). The body may
  later fault or diverge; the entry still counts. A guard refusal does not count.
* Runs (`Run`): finite prefixes of `step` from any configuration, administrative and semantic
  steps alike, well formed or not; `acceptedEntries k cs` counts the accepted entries at root
  `k`. Infinite runs (`InfRun`) are read through their prefixes.
* The law (`acceptedEntries_le_one`): for every `Variant` (all three policies, both values of
  `share`, all six modes), every start and every run prefix, root `k` has at most one accepted
  entry. The proof is an induction on the prefix with the potential `permit`: one for a live
  entry or a label not yet allocated, zero for a used entry or an absorbing control
  (`permit_step`, `acceptedEntries_add_permit_le`). `heap_cases` lists the heap changes of one
  step: none, a fresh live entry (`make`), a change that keeps `live` (`close`, `rekey`,
  `bump`), the accepted entry, and the `rollback` unwind. An initially used root is never
  entered (`used_root_never_entered`). Every prefix of an infinite run has at most one
  (`infRun_acceptedEntries_le_one`). A path of `concrete V` (the system of `eta_obs`) from a
  well-formed start reads a run prefix of the same length with at most one entry
  (`path_acceptedEntries_le_one`).
* Rollback. The `rollback` cell sets `live := true` in `unwindHeap`, only while an absorbing
  outcome unwinds a forwarding frame. An absorbing control stays absorbing (`done_absorbing`),
  so no request runs after the revival and the count stays at most one. Conservation (count plus
  final heap permission equals the initial one, `acceptedEntries_add_permitH`) holds for the
  other five modes on every run, and for `rollback` on every run that does not end in an
  absorbing outcome. At an absorbing end `rollback` breaks it: the pin
  `rollback_revives_after_entry` has one entry and a live root at the end.
* Exactly once iff spent (`exactly_once_iff_spent`): from a held permission, under the same
  premise as conservation (every prefix outside `rollback`, faulted and refused ends included),
  the count is one iff the permission is spent at the end (`Spent`). `Spent`
  is the disposition premise in the part of `NoAbandon`; this machine has no ghost log.
* Refusal (`guard_refusal_keeps_permission`, `refusal_step`): every refusal at a request, at a
  root or at a cell, changes only the control.
* Forwarded refusal (`survivor_erases_to_root`): along a dispatch run (requests, and refusals
  that pass forwarding frames) that ends in a refusal, the survivor erases to the root of the
  requested owner and the heap is unchanged. When the mode retries (`Retries`: not `early`,
  `late` or `cached`), the survivor is the root and the reason is the root's (`RootRefusal`).
  The premise is the `cells` field of `WF` (`CellsOk`).
* Pins (by `decide` over the deterministic `trace`): two aliases of one root
  (`alias_force_once`) and force then discard (`force_discard_once`), one entry for every
  policy and mode; the early cell's used refusal (`early_used_refusal`: no entry at the root,
  the root still live, the cell spent, the survivor erasing to the root) against the reference
  retry (`reference_guard_refusal_retries`); a faulting body under `rollback` and under the
  reference cell (`rollback_revives_after_entry`, `reference_fault_spends`); a diverging body on
  an infinite run (`loop_infRun`, `loop_entered_once`).

Non-claims. No statement of reference uniqueness: several aliases reach one permission, and the
law says nothing about them. No count for the `fwd` cells (the commit bit of `early` and `late`
is an action-count device, not the law). No cross-run reuse of a revived permission. No
generated code: the count at `desc::Once` is `force_once` and `discard_excludes_force` in
`MinervaExtract/Desc/Store.lean`; this is a reference machine under `Minerva.Affect`. No
`NoAbandon` theory: `Spent` is a premise. No late-commit theorem: nothing here says that the
commit of a `late` cell at dispatch is followed by exactly one root entry, and `ranked` is not
extended to `late` (Q283).

Citations. report `R:396-411` (the law, the counting event, the rollback qualification);
 intake, sections "One-shot: the law against its enforcement" and "Root-entry law and the
Desc lane"; register Q281, Q56, P68, O36. Step rules: `OnceEta.reqStep` (the accepted branch),
`OnceEta.cellStep` (the early refusal as used, reason 1), `OnceEta.unwindHeap` (the revival).
-/

namespace Minerva.Affect.OnceRootEntry

open Minerva.Affect.OnceEta

/-! ## The counting event and the permission -/

/-- The request at `d` is an accepted entry at ordinary root `k`: the control requests `.ord k`
at some port and the root accepts. -/
def isAccepted (k : Nat) (d : Cfg) : Bool :=
  match d.ctl with
  | .req p (.ord j) => j == k && accepts d.heap p (.ord j)
  | _ => false

/-- An accepted entry is a request at `.ord k` with a live entry and a passing guard. -/
theorem isAccepted_iff {k : Nat} {d : Cfg} :
    isAccepted k d = true ↔ ∃ (p : Port) (e : Entry), d.ctl = .req p (.ord k) ∧
      d.heap[k]? = some e ∧ e.live = true ∧ e.guard p = true := by
  unfold isAccepted
  split
  · rename_i p j hc
    simp only [Bool.and_eq_true, beq_iff_eq, accepts]
    constructor
    · rintro ⟨rfl, ha⟩
      revert ha
      split
      · rename_i e he
        intro ha
        simp only [Bool.and_eq_true] at ha
        exact ⟨p, e, hc, he, ha.1, ha.2⟩
      · simp
    · rintro ⟨p', e, hc', he, hl, hg⟩
      rw [hc] at hc'
      simp only [Ctl.req.injEq, Owner.ord.injEq] at hc'
      obtain ⟨rfl, rfl⟩ := hc'
      simp [he, hl, hg]
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p e hc
    exact absurd hc (hn p k)

/-- The configuration after an entry at root `k` through port `p`: the permission is consumed
and the selected body starts under a call frame. -/
def enter (d : Cfg) (k : Nat) (e : Entry) (p : Port) : Cfg :=
  ⟨d.heap.set k { e with live := false }, d.priv, .nat k :: e.env, .eval (e.body p),
    .call d.regs :: d.stack⟩

/-- The counting event. An accepted entry consumes the permission and starts the selected body
in one step, in every variant. -/
theorem accepted_enters (V : Variant) {k : Nat} {d : Cfg} (h : isAccepted k d = true) :
    ∃ (p : Port) (e : Entry), d.ctl = .req p (.ord k) ∧ d.heap[k]? = some e ∧
      step V d = some (some .tau, enter d k e p) := by
  obtain ⟨p, e, hc, he, hl, hg⟩ := isAccepted_iff.1 h
  refine ⟨p, e, hc, he, ?_⟩
  simp [step, hc, reqStep, he, hl, hg, tau, enter]

/-- The permission at root `k` of a heap: one for a live entry and for a label not yet
allocated, zero for a used entry. -/
def permitH (k : Nat) (heap : List Entry) : Nat :=
  match heap[k]? with
  | some e => if e.live then 1 else 0
  | none => 1

/-! ## One step at a root -/

theorem permitH_append {k : Nat} {heap : List Entry} {e : Entry} (he : e.live = true) :
    permitH k (heap ++ [e]) = permitH k heap := by
  unfold permitH
  rcases Nat.lt_trichotomy k heap.length with hk | hk | hk
  · rw [List.getElem?_append_left hk]
  · subst hk; simp [he]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem permitH_set {k j : Nat} {heap : List Entry} {e e' : Entry} (hj : heap[j]? = some e)
    (hl : e'.live = e.live) : permitH k (heap.set j e') = permitH k heap := by
  unfold permitH
  rw [List.getElem?_set]
  by_cases h : j = k
  · subst h
    have : j < heap.length := (List.getElem?_eq_some_iff.1 hj).1
    rw [List.getElem?_eq_getElem this] at hj
    simp only [Option.some.injEq] at hj
    simp [this, hj, hl]
  · simp [h]

theorem permitH_set_ne {k j : Nat} {heap : List Entry} (e' : Entry) (h : j ≠ k) :
    permitH k (heap.set j e') = permitH k heap := by
  unfold permitH
  rw [List.getElem?_set_ne h]

/-- The heap change of one step, every variant: none; a fresh live entry; a change at one entry
that keeps `live`; the accepted entry; or a `rollback` unwind of an absorbing outcome. -/
theorem heap_cases (V : Variant) {d d' : Cfg} {l : Option Lab} (h : step V d = some (l, d')) :
    d'.heap = d.heap ∨ (∃ e : Entry, e.live = true ∧ d'.heap = d.heap ++ [e]) ∨
      (∃ (j : Nat) (e e' : Entry), d.heap[j]? = some e ∧ e'.live = e.live ∧
        d'.heap = d.heap.set j e') ∨
      (∃ (p : Port) (j : Nat) (e : Entry), d.ctl = .req p (.ord j) ∧ d.heap[j]? = some e ∧
        e.live = true ∧ e.guard p = true ∧ d'.heap = d.heap.set j { e with live := false }) ∨
      (V.mode = .rollback ∧ ∃ a, d.ctl = .done a) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c =>
      cases c <;> simp only [step, evalStep, tau, toWrong] at h <;> (repeat' split at h) <;>
        simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨-, rfl⟩ := h
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, by assumption, by rfl, rfl⟩))
        | (simp only [fwdHeap, bumpGen]
           (repeat' split) <;> first
             | exact Or.inl rfl
             | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, by assumption, by rfl, rfl⟩)))
  | val v =>
      simp only [step, retStep] at h
      split at h <;> simp only [tau, admin, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        obtain ⟨-, rfl⟩ := h <;> exact Or.inl rfl
  | done a =>
      simp only [step, abortStep] at h
      by_cases hm : V.mode = .rollback
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, a, rfl⟩)))
      split at h <;> simp only [tau, admin, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        obtain ⟨-, rfl⟩ := h <;>
        first | exact Or.inl rfl | exact Or.inl (by simp [unwindHeap, hm])
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          split at h
          · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact Or.inl rfl
          · rename_i e he
            split at h
            · split at h
              · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                exact Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨p, k, e, rfl, he, ‹_›, ‹_›, rfl⟩)))
              · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h; exact Or.inl rfl
            · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h; exact Or.inl rfl
      | fwd n =>
          simp only [step, reqStep] at h
          split at h
          · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact Or.inl rfl
          · simp only [cellStep] at h
            split at h <;> (repeat' split at h) <;>
              simp only [tau, admin, Option.some.injEq, Prod.mk.injEq] at h <;>
              obtain ⟨-, rfl⟩ := h <;> exact Or.inl rfl

/-- The permission at root `k` of a configuration: zero once the control is absorbing, since
no request runs again; otherwise the permission of the heap. -/
def permit (k : Nat) (d : Cfg) : Nat :=
  match d.ctl with
  | .done _ => 0
  | _ => permitH k d.heap

theorem permitH_le_one (k : Nat) (heap : List Entry) : permitH k heap ≤ 1 := by
  unfold permitH; split
  · split <;> omega
  · exact Nat.le_refl 1

theorem permit_le_permitH (k : Nat) (d : Cfg) : permit k d ≤ permitH k d.heap := by
  unfold permit; split <;> omega

theorem permit_le_one (k : Nat) (d : Cfg) : permit k d ≤ 1 :=
  Nat.le_trans (permit_le_permitH k d) (permitH_le_one k d.heap)

/-- An absorbing control stays absorbing. -/
theorem done_absorbing (V : Variant) {d d' : Cfg} {l : Option Lab} {a : Abs}
    (hd : d.ctl = .done a) (h : step V d = some (l, d')) : d'.ctl = .done a := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hd
  subst hd
  simp only [step, abortStep] at h
  split at h <;> simp only [tau, admin, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;> rfl

theorem isAccepted_done {k : Nat} {d : Cfg} {a : Abs} (hd : d.ctl = .done a) :
    isAccepted k d = false := by
  simp [isAccepted, hd]

/-- One step at root `k`: the heap permission falls by one exactly at an accepted entry and is
otherwise kept, except where a `rollback` cell unwinds an absorbing outcome. -/
theorem permitH_step (V : Variant) {d d' : Cfg} {l : Option Lab} (k : Nat)
    (h : step V d = some (l, d')) (hV : V.mode ≠ .rollback ∨ ∀ a, d.ctl ≠ .done a) :
    permitH k d'.heap + (if isAccepted k d then 1 else 0) = permitH k d.heap := by
  cases ha : isAccepted k d
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rcases heap_cases V h with h1 | ⟨e, he, h1⟩ | ⟨j, e, e', hj, hl, h1⟩ |
        ⟨p, j, e, hc, hj, hl, hg, h1⟩ | ⟨hm, a, hc⟩
    · rw [h1]
    · rw [h1, permitH_append he]
    · rw [h1, permitH_set hj hl]
    · have hjk : j ≠ k := by
        rintro rfl
        rw [isAccepted_iff.2 ⟨p, e, hc, hj, hl, hg⟩] at ha
        exact Bool.noConfusion ha
      rw [h1, permitH_set_ne _ hjk]
    · rcases hV with hV | hV
      · exact absurd hm hV
      · exact absurd hc (hV a)
  · obtain ⟨p, e, hc, he, hs⟩ := accepted_enters V ha
    rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hl := (isAccepted_iff.1 ha)
    obtain ⟨p', e', hc', he', hl', -⟩ := hl
    rw [he] at he'
    simp only [Option.some.injEq] at he'
    subst he'
    have hk : k < d.heap.length := (List.getElem?_eq_some_iff.1 he).1
    have hek : d.heap[k] = e := by simpa [List.getElem?_eq_getElem hk] using he
    simp [enter, permitH, hk, hek, hl']

/-- One step at root `k`, every variant: the configuration permission falls by at least one at
an accepted entry and never rises. -/
theorem permit_step (V : Variant) {d d' : Cfg} {l : Option Lab} (k : Nat)
    (h : step V d = some (l, d')) :
    permit k d' + (if isAccepted k d then 1 else 0) ≤ permit k d := by
  by_cases hd : ∃ a, d.ctl = .done a
  · obtain ⟨a, hd⟩ := hd
    have hd' := done_absorbing V hd h
    simp [permit, hd, hd', isAccepted_done hd]
  · have hd₀ : ∀ a, d.ctl ≠ .done a := fun a ha => hd ⟨a, ha⟩
    have heq := permitH_step V k h (Or.inr hd₀)
    have hp : permit k d = permitH k d.heap := by
      unfold permit; split
      · rename_i a ha; exact absurd ha (hd₀ a)
      · rfl
    have := permit_le_permitH k d'
    omega

/-! ## Runs and the count -/

/-- A finite run prefix of variant `V` from `d` to `e`. `cs` lists the configurations that
step, in order. Administrative and semantic steps both count as steps; the configurations need
not be well formed. -/
inductive Run (V : Variant) : Cfg → List Cfg → Cfg → Prop
  | nil (d : Cfg) : Run V d [] d
  | cons {d d' e : Cfg} {l : Option Lab} {cs : List Cfg} :
      step V d = some (l, d') → Run V d' cs e → Run V d (d :: cs) e

/-- The accepted entries at ordinary root `k` along a run prefix, force and discard together. -/
def acceptedEntries (k : Nat) (cs : List Cfg) : Nat :=
  cs.countP (fun d => isAccepted k d)

theorem acceptedEntries_cons (k : Nat) (d : Cfg) (cs : List Cfg) :
    acceptedEntries k (d :: cs) = acceptedEntries k cs + (if isAccepted k d then 1 else 0) := by
  simp [acceptedEntries, List.countP_cons]

theorem Run.snoc {V : Variant} {d e e' : Cfg} {l : Option Lab} {cs : List Cfg}
    (h : Run V d cs e) (hs : step V e = some (l, e')) : Run V d (cs ++ [e]) e' := by
  induction h with
  | nil d => exact .cons hs (.nil _)
  | cons h₁ _ ih => exact .cons h₁ (ih hs)

/-- A run from an absorbing control ends at the same absorbing control. -/
theorem Run.done {V : Variant} {d e : Cfg} {cs : List Cfg} {a : Abs} (h : Run V d cs e)
    (hd : d.ctl = .done a) : e.ctl = .done a := by
  induction h with
  | nil => exact hd
  | cons h₁ _ ih => exact ih (done_absorbing V hd h₁)

/-- The root-entry law, potential form. For every variant and every run prefix, the accepted
entries at root `k` plus the final permission are at most the initial permission. -/
theorem acceptedEntries_add_permit_le {V : Variant} {d e : Cfg} {cs : List Cfg} (k : Nat)
    (h : Run V d cs e) : acceptedEntries k cs + permit k e ≤ permit k d := by
  induction h with
  | nil => simp [acceptedEntries]
  | cons h₁ _ ih =>
      rw [acceptedEntries_cons]
      have := permit_step V k h₁
      omega

/-- The root-entry law (Q281). For every variant (policy, register aliasing and forwarding mode,
`rollback` included), every configuration and every run prefix from it, root `k` has at most
one accepted entry, force and discard together. -/
theorem acceptedEntries_le_one {V : Variant} {d e : Cfg} {cs : List Cfg} (k : Nat)
    (h : Run V d cs e) : acceptedEntries k cs ≤ 1 := by
  have := acceptedEntries_add_permit_le k h
  have := permit_le_one k d
  omega

/-- An initially used root is never entered: if the permission at root `k` is spent at the
start, every run prefix has no accepted entry there. -/
theorem used_root_never_entered {V : Variant} {d e : Cfg} {cs : List Cfg} (k : Nat)
    (h : Run V d cs e) (hd : permitH k d.heap = 0) : acceptedEntries k cs = 0 := by
  have := acceptedEntries_add_permit_le k h
  have := permit_le_permitH k d
  omega

/-- Conservation. Without `rollback`, or on a run that does not end in an absorbing outcome,
the accepted entries at root `k` plus the final heap permission equal the initial one. -/
theorem acceptedEntries_add_permitH {V : Variant} {d e : Cfg} {cs : List Cfg} (k : Nat)
    (h : Run V d cs e) (hV : V.mode ≠ .rollback ∨ ∀ a, e.ctl ≠ .done a) :
    acceptedEntries k cs + permitH k e.heap = permitH k d.heap := by
  induction h with
  | nil => simp [acceptedEntries]
  | @cons d₀ d₁ e₁ l₁ cs₁ h₁ hr ih =>
      rw [acceptedEntries_cons]
      have hd : V.mode ≠ .rollback ∨ ∀ a, d₀.ctl ≠ Ctl.done a := by
        rcases hV with hV | hV
        · exact Or.inl hV
        · exact Or.inr fun a ha => hV a (hr.done (done_absorbing V ha h₁))
      have := permitH_step V k h₁ hd
      have := ih hV
      omega

/-- The permission at root `k` is spent: the entry exists and is not live. -/
def Spent (k : Nat) (d : Cfg) : Prop :=
  ∃ e : Entry, d.heap[k]? = some e ∧ e.live = false

theorem permitH_eq_zero_iff (k : Nat) (heap : List Entry) :
    permitH k heap = 0 ↔ ∃ e : Entry, heap[k]? = some e ∧ e.live = false := by
  unfold permitH
  split
  · rename_i e he
    cases hl : e.live <;> simp [he, hl]
  · rename_i he
    simp [he]

/-- Exactly once iff spent. From a start at which root `k` holds its permission (a live entry or
a label not yet allocated), on every run prefix in a variant without `rollback` (faulted and
refused ends included), and on a `rollback` run that does not end in an absorbing outcome, root
`k` has exactly one accepted entry iff its permission is spent at the
end. The disposition premise plays the part of `NoAbandon`. -/
theorem exactly_once_iff_spent {V : Variant} {d e : Cfg} {cs : List Cfg} (k : Nat)
    (h : Run V d cs e) (hd : permitH k d.heap = 1)
    (hV : V.mode ≠ .rollback ∨ ∀ a, e.ctl ≠ .done a) :
    acceptedEntries k cs = 1 ↔ Spent k e := by
  have hc := acceptedEntries_add_permitH k h hV
  have hz := permitH_eq_zero_iff k e.heap
  unfold Spent
  constructor
  · intro h1; exact hz.1 (by omega)
  · intro h1; have := hz.2 h1; omega

/-! ## Infinite runs -/

/-- An infinite run of variant `V`: every configuration steps to the next. -/
def InfRun (V : Variant) (r : Nat → Cfg) : Prop :=
  ∀ i, ∃ l, step V (r i) = some (l, r (i + 1))

/-- Each prefix of an infinite run is a run prefix. -/
theorem InfRun.prefix {V : Variant} {r : Nat → Cfg} (h : InfRun V r) (n : Nat) :
    Run V (r 0) ((List.range n).map r) (r n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
      obtain ⟨l, hs⟩ := h n
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact ih.snoc hs

/-- The root-entry law on an infinite run: every prefix has at most one accepted entry at
root `k`. A body that diverges after its entry counts once. -/
theorem infRun_acceptedEntries_le_one {V : Variant} {r : Nat → Cfg} (h : InfRun V r)
    (k n : Nat) : acceptedEntries k ((List.range n).map r) ≤ 1 :=
  acceptedEntries_le_one k (h.prefix n)

/-- A path of the concrete system of `eta_obs` reads a run prefix of the same length, so the law
holds on it: for every variant, every well-formed start (`init F K` included) and every path,
root `k` has at most one accepted entry. -/
theorem path_acceptedEntries_le_one {V : Variant} {w : List (Option Lab)} {d e : Good}
    (h : (concrete V).Path w d e) (k : Nat) :
    ∃ cs : List Cfg, Run V d.1 cs e.1 ∧ cs.length = w.length ∧ acceptedEntries k cs ≤ 1 := by
  induction h with
  | nil p => exact ⟨[], .nil _, rfl, by simp [acceptedEntries]⟩
  | cons hs _ ih =>
      obtain ⟨cs, hr, hl, -⟩ := ih
      have hr' := Run.cons hs hr
      exact ⟨_, hr', by simp [hl], acceptedEntries_le_one k hr'⟩

/-! ## Refusal keeps the permission -/

/-- A guard refusal at an ordinary root rejects with reason 0 and the root as survivor and
changes nothing else, in every variant: the permission stays live. -/
theorem guard_refusal_keeps_permission (V : Variant) {d : Cfg} {p : Port} {k : Nat} {e : Entry}
    (hc : d.ctl = .req p (.ord k)) (hk : d.heap[k]? = some e) (hl : e.live = true)
    (hg : e.guard p = false) :
    step V d = some (some .tau, { d with ctl := reject 0 (.ord k) }) ∧
      permitH k { d with ctl := reject 0 (.ord k) }.heap = 1 := by
  refine ⟨by simp [step, hc, reqStep, hk, hl, hg, tau], ?_⟩
  simp [permitH, hk, hl]

/-- Every refusal at a request, at a root or at a cell and in every variant, changes only the
control: heap, cells, registers and stack are kept. -/
theorem refusal_step (V : Variant) {d d' : Cfg} {l : Option Lab} {p : Port} {o : Owner}
    {n : Nat} {s : Owner} (hc : d.ctl = .req p o) (h : step V d = some (l, d'))
    (hr : d'.ctl = reject n s) : d' = { d with ctl := reject n s } := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hc
  subst hc
  cases o with
  | ord k =>
      simp only [step, reqStep] at h
      split at h
      · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; simp [reject] at hr
      · split at h
        · split at h
          · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp [reject] at hr
          · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; simp only at hr; rw [hr]
        · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; simp only at hr; rw [hr]
  | fwd m =>
      simp only [step, reqStep] at h
      split at h
      · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; simp [reject] at hr
      · simp only [cellStep] at h
        split at h <;> (repeat' split at h) <;>
          simp only [tau, admin, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨-, rfl⟩ := h <;>
          first
            | (simp [reject] at hr; done)
            | (simp only [reject, Ctl.val.injEq, Val.inr.injEq, Val.pair.injEq, Val.nat.injEq,
                Val.own.injEq] at hr
               obtain ⟨rfl, rfl⟩ := hr
               rfl)

/-! ## Forwarded refusal: the survivor erases to the root -/

/-- The cells agree with their targets (the `cells` field of `WF`). -/
def CellsOk (priv : List Cell) : Prop := ∀ c ∈ priv, c.Ok priv

/-- Spending a cell keeps every root. -/
theorem root_set_spent {priv : List Cell} {n : Nat} {c : Cell} (hn : priv[n]? = some c)
    (o : Owner) : root (priv.set n { c with live := false }) o = root priv o := by
  cases o with
  | ord k => rfl
  | fwd m =>
      by_cases hm : n = m
      · subst hm
        have hlt : n < priv.length := (List.getElem?_eq_some_iff.1 hn).1
        have hc : priv[n] = c := by simpa [List.getElem?_eq_getElem hlt] using hn
        simp [root, hlt, hc]
      · simp [root, List.getElem?_set_ne hm]

theorem cellOk_set_spent {priv : List Cell} {n : Nat} {c x : Cell} (hn : priv[n]? = some c)
    (hx : x.Ok priv) : x.Ok (priv.set n { c with live := false }) := by
  unfold Cell.Ok at hx ⊢
  revert hx
  cases x.target with
  | ord k => exact id
  | fwd m =>
      rintro ⟨c', hc', hr, hd⟩
      by_cases hm : n = m
      · subst hm
        rw [hn] at hc'
        simp only [Option.some.injEq] at hc'
        subst hc'
        have hlt : n < priv.length := (List.getElem?_eq_some_iff.1 hn).1
        exact ⟨{ c with live := false }, by simp [hlt], hr, hd⟩
      · exact ⟨c', by rw [List.getElem?_set_ne hm]; exact hc', hr, hd⟩

/-- Spending a cell (`live := false`) keeps the cells in agreement with their targets. -/
theorem cellsOk_set_spent {priv : List Cell} {n : Nat} {c : Cell} (hn : priv[n]? = some c)
    (h : CellsOk priv) : CellsOk (priv.set n { c with live := false }) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact cellOk_set_spent hn (h x hx)
  · exact cellOk_set_spent hn (h c (List.mem_of_getElem? hn))

/-- The modes whose cell never refuses on its own: every refusal comes from the root. -/
def Retries (V : Variant) : Prop := V.mode ≠ .early ∧ V.mode ≠ .late ∧ V.mode ≠ .cached

/-- The reason that root `.ord k` gives on heap `H` when it refuses: 0 (guard) while live, 1
(used) otherwise. -/
def RootRefusal (H : List Entry) (s : Owner) (n : Nat) : Prop :=
  ∃ (k : Nat) (e : Entry), s = .ord k ∧ H[k]? = some e ∧ n = if e.live then 0 else 1

/-- The dispatch invariant towards root `r` over heap `H`: a pending request names an owner
with root `r`; a refusal names a survivor with root `r` (when the mode retries, the survivor is
`r` and the reason is the root's), and the heap is `H` at both. -/
structure Dispatch (V : Variant) (r : Owner) (H : List Entry) (d : Cfg) : Prop where
  cells : CellsOk d.priv
  req : ∀ p o, d.ctl = .req p o → root d.priv o = r ∧ d.heap = H
  rej : ∀ n s, d.ctl = reject n s →
    root d.priv s = r ∧ d.heap = H ∧ (Retries V → s = r ∧ RootRefusal H s n)

/-- A dispatch configuration: a pending request, or a refusal that passes a forwarding frame. -/
def Dispatching (d : Cfg) : Prop :=
  (∃ p o, d.ctl = .req p o) ∨ ((∃ n s, d.ctl = reject n s) ∧ ∃ o t, d.stack = .fw o :: t)

/-- One dispatch step keeps the dispatch invariant, every variant. -/
theorem dispatch_step (V : Variant) {r : Owner} {H : List Entry} {d d' : Cfg} {l : Option Lab}
    (hI : Dispatch V r H d) (hd : Dispatching d) (h : step V d = some (l, d')) :
    Dispatch V r H d' := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  rcases hd with ⟨p, o, hc⟩ | ⟨⟨n, s, hc⟩, o, t, hs⟩
  · simp only at hc
    subst hc
    obtain ⟨hro, hH⟩ := hI.req p o rfl
    simp only at hro hH
    subst hH
    cases o with
    | ord k =>
        simp only [step, reqStep] at h
        split at h
        · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨hI.cells, by simp, by simp [reject]⟩
        · rename_i e he
          split at h
          · split at h
            · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hI.cells, by simp, by simp [reject]⟩
            · rename_i hl _
              simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              refine ⟨hI.cells, by simp [reject], ?_⟩
              intro n s hr
              simp only [reject, Ctl.val.injEq, Val.inr.injEq, Val.pair.injEq, Val.nat.injEq,
                Val.own.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact ⟨hro, rfl, fun _ => ⟨hro, k, e, rfl, he, by simp [hl]⟩⟩
          · rename_i hl
            simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            refine ⟨hI.cells, by simp [reject], ?_⟩
            intro n s hr
            simp only [reject, Ctl.val.injEq, Val.inr.injEq, Val.pair.injEq, Val.nat.injEq,
              Val.own.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact ⟨hro, rfl, fun _ => ⟨hro, k, e, rfl, he, by simp [hl]⟩⟩
    | fwd m =>
        simp only [step, reqStep] at h
        split at h
        · simp only [toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨hI.cells, by simp, by simp [reject]⟩
        · rename_i c hn
          have hfol := (cell_follows hI.cells hn).1
          have hroot : root priv (.fwd m) = c.root := by simp [root, hn]
          -- the forwarded request names the target, whose root is the cell's root
          have fwdSame : Dispatch V r heap
              ⟨heap, priv, regs, .req p c.target, .fw (.fwd m) :: stack⟩ :=
            ⟨hI.cells, fun p' o' hr => by
              simp only [Ctl.req.injEq] at hr
              obtain ⟨-, rfl⟩ := hr
              exact ⟨hfol.trans (hroot.symm.trans hro), rfl⟩, by simp [reject]⟩
          have fwdSpent : Dispatch V r heap
              ⟨heap, priv.set m { c with live := false }, regs, .req p c.target,
                .fw (.fwd m) :: stack⟩ :=
            ⟨cellsOk_set_spent hn hI.cells, fun p' o' hr => by
              simp only [Ctl.req.injEq] at hr
              obtain ⟨-, rfl⟩ := hr
              exact ⟨(root_set_spent hn _).trans (hfol.trans (hroot.symm.trans hro)), rfl⟩,
              by simp [reject]⟩
          have rejSame : ∀ q, V.mode = .early ∨ V.mode = .late ∨ V.mode = .cached →
              Dispatch V r heap ⟨heap, priv, regs, reject q (.fwd m), stack⟩ := by
            intro q hmode
            refine ⟨hI.cells, by simp [reject], ?_⟩
            intro n s hr
            simp only [reject, Ctl.val.injEq, Val.inr.injEq, Val.pair.injEq, Val.nat.injEq,
              Val.own.injEq] at hr
            obtain ⟨-, rfl⟩ := hr
            refine ⟨hro, rfl, fun hR => absurd hR ?_⟩
            intro hR
            rcases hmode with hm | hm | hm
            · exact absurd hm hR.1
            · exact absurd hm hR.2.1
            · exact absurd hm hR.2.2
          simp only [cellStep] at h
          split at h <;> (repeat' split at h) <;>
            simp only [tau, admin, Option.some.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨-, rfl⟩ := h
          all_goals first
            | exact fwdSame
            | exact fwdSpent
            | exact rejSame _ (by simp_all)
  · simp only at hc hs
    subst hc hs
    simp only [step, retStep, reject, admin, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨hI.cells, fun p o hr => hI.req p o hr, fun n s hr => hI.rej n s hr⟩

/-- Retry transparency (Q281). For every variant, a request at owner `o` whose dispatch run
(requests, and refusals that pass forwarding frames) ends in a refusal returns a survivor whose
erasure is the root of `o`, and the heap is unchanged: no permission is consumed. When the mode
retries (`Retries`), the survivor is the root itself and the reason is the root's. The cells
must agree with their targets (the `cells` field of `WF`). -/
theorem survivor_erases_to_root {V : Variant} {d e : Cfg} {cs : List Cfg} {p : Port}
    {o s : Owner} {n : Nat} (hcells : CellsOk d.priv) (hd : d.ctl = .req p o)
    (h : Run V d cs e) (hcs : ∀ c ∈ cs, Dispatching c) (he : e.ctl = reject n s) :
    (Val.own s).erase e.priv = .own (root d.priv o) ∧ e.heap = d.heap ∧
      (Retries V → s = root d.priv o ∧ RootRefusal d.heap s n) := by
  have h₀ : Dispatch V (root d.priv o) d.heap d :=
    ⟨hcells, fun p' o' hr => by
      rw [hd] at hr
      simp only [Ctl.req.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨rfl, rfl⟩, fun n s hr => by rw [hd] at hr; simp [reject] at hr⟩
  have key : ∀ {d₁ e₁ : Cfg} {cs₁ : List Cfg}, Run V d₁ cs₁ e₁ →
      (∀ c ∈ cs₁, Dispatching c) →
      Dispatch V (root d.priv o) d.heap d₁ → Dispatch V (root d.priv o) d.heap e₁ := by
    intro d₁ e₁ cs₁ hr
    induction hr with
    | nil => exact fun _ hI => hI
    | cons h₁ _ ih =>
        intro hall hI
        exact ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
          (dispatch_step V hI (hall _ List.mem_cons_self) h₁)
  obtain ⟨h1, h2, h3⟩ := (key h hcs h₀).rej n s he
  exact ⟨by simp [Val.erase, h1], h2, h3⟩

/-! ## Deterministic runs -/

/-- The run of `V` from `d` with fuel `n`: the configurations that step and the endpoint. -/
def trace (V : Variant) : Nat → Cfg → List Cfg × Cfg
  | 0, d => ([], d)
  | n + 1, d =>
      match step V d with
      | none => ([], d)
      | some (_, d') => (d :: (trace V n d').1, (trace V n d').2)

/-- The deterministic run is a run prefix. -/
theorem trace_run (V : Variant) (n : Nat) (d : Cfg) :
    Run V d (trace V n d).1 (trace V n d).2 := by
  induction n generalizing d with
  | zero => exact .nil d
  | succ n ih =>
      simp only [trace]
      split
      · exact .nil d
      · rename_i l d' h
        exact .cons h (ih d')

/-- The `n`-th configuration of the run of `V` from `d`; a halted configuration stays. -/
def iter (V : Variant) (d : Cfg) : Nat → Cfg
  | 0 => d
  | n + 1 =>
      match step V (iter V d n) with
      | some (_, d') => d'
      | none => iter V d n

/-- A run that never halts is infinite. -/
theorem iter_infRun (V : Variant) (d : Cfg) (h : ∀ i, (step V (iter V d i)).isSome) :
    InfRun V (iter V d) := by
  intro i
  have hi := h i
  revert hi
  cases hs : step V (iter V d i) with
  | none => simp
  | some q => intro _; exact ⟨q.1, by simp [iter, hs]⟩

/-- A run that reaches a silent self-loop after `m` steps without halting before is infinite. -/
theorem iter_infRun_of_cycle (V : Variant) (d : Cfg) (m : Nat) {l : Option Lab}
    (hpre : ∀ i < m, (step V (iter V d i)).isSome)
    (hc : step V (iter V d m) = some (l, iter V d m)) :
    InfRun V (iter V d) := by
  have hstay : ∀ j, iter V d (m + j) = iter V d m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc, iter, ih, hc]
  apply iter_infRun
  intro i
  by_cases hi : i < m
  · exact hpre i hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [hstay j, hc]
    rfl

/-! ## Pins -/

/-- One open frame label (root 0); the pinned suspensions are root 1. -/
def pinFrame : List Entry := [⟨0, true, true, true, true, .lit 0, .lit 0, []⟩]

/-- The variant with policy `P`, aliasing `share` and mode `m`. -/
def pinVar (P : Policy) (share : Bool) (m : Mode) : Variant := ⟨P, share, m⟩

/-- The pinned run of program `K` with fuel 100. -/
def pinRun (V : Variant) (K : Code) : List Cfg × Cfg := trace V 100 (init pinFrame K)

/-- Two aliases of root 1, the root and a cell on it: force through the cell, then force the
root. -/
def aliasForceCtx : Code :=
  .seq (.make (.lit 0) (.lit 0) [] true true)
    (.seq (.fwd 0) (.seq (.req .force 0) (.req .force 2)))

/-- Two aliases, one root, every policy and mode: one accepted entry; the second request is
refused as used (reason 1) with the root as survivor. -/
theorem alias_force_once (P : Policy) (m : Mode) :
    acceptedEntries 1 (pinRun (pinVar P true m) aliasForceCtx).1 = 1 ∧
      (pinRun (pinVar P true m) aliasForceCtx).2.ctl = reject 1 (.ord 1) ∧
      (pinRun (pinVar P true m) aliasForceCtx).2.stack = [] := by
  cases P <;> cases m <;> decide

/-- Force, then discard, of one root through two aliased registers. -/
def forceDiscardCtx : Code :=
  .seq (.make (.lit 0) (.lit 0) [] true true) (.seq (.req .force 0) (.req .discard 1))

/-- Force then discard on one root, every policy and mode: one accepted entry, force and
discard counted together; the discard is refused as used. -/
theorem force_discard_once (P : Policy) (m : Mode) :
    acceptedEntries 1 (pinRun (pinVar P true m) forceDiscardCtx).1 = 1 ∧
      (pinRun (pinVar P true m) forceDiscardCtx).2.ctl = reject 1 (.ord 1) := by
  cases P <;> cases m <;> decide

/-- A suspension whose discard guard refuses, wrapped by a cell, discarded twice through the
cell (the `aliasCtx` of the E4 pins). -/
def guardTwiceCtx : Code :=
  .seq (.make (.lit 0) (.lit 0) [] true false)
    (.seq (.fwd 0) (.seq (.req .discard 0) (.req .discard 1)))

/-- The early cell's used refusal. The first discard is a guard refusal at the root; the early
cell is spent at dispatch, so the second discard is refused at the cell (reason 1). Root 1 has
no accepted entry and keeps its permission while the cell is spent; the survivor is the cell,
whose erasure is root 1. -/
theorem early_used_refusal (P : Policy) :
    acceptedEntries 1 (pinRun (pinVar P true .early) guardTwiceCtx).1 = 0 ∧
      permitH 1 (pinRun (pinVar P true .early) guardTwiceCtx).2.heap = 1 ∧
      ((pinRun (pinVar P true .early) guardTwiceCtx).2.priv[0]?.map Cell.live) = some false ∧
      (pinRun (pinVar P true .early) guardTwiceCtx).2.ctl = reject 1 (.fwd 0) ∧
      root (pinRun (pinVar P true .early) guardTwiceCtx).2.priv (.fwd 0) = .ord 1 := by
  cases P <;> decide

/-- The same program through the reference cell: the second discard reaches the root and is a
guard refusal again (reason 0), with the root as survivor. -/
theorem reference_guard_refusal_retries (P : Policy) :
    acceptedEntries 1 (pinRun (pinVar P true .reference) guardTwiceCtx).1 = 0 ∧
      permitH 1 (pinRun (pinVar P true .reference) guardTwiceCtx).2.heap = 1 ∧
      (pinRun (pinVar P true .reference) guardTwiceCtx).2.ctl = reject 0 (.ord 1) := by
  cases P <;> decide

/-- The flat rollback witness: force through a cell into a body that faults with its own label
as footprint. -/
def faultCtx : Code :=
  .seq (.make (.fault [0]) (.lit 0) [] true true) (.seq (.fwd 0) (.req .force 0))

/-- Rollback. A body that faults counts as an entry. Under `returns` the rollback cell revives
root 1 while the fault unwinds: the count is still one, but the final heap permission is one, so
conservation (`acceptedEntries_add_permitH`) fails at an absorbing end. -/
theorem rollback_revives_after_entry :
    acceptedEntries 1 (pinRun (pinVar .returns false .rollback) faultCtx).1 = 1 ∧
      permitH 1 (pinRun (pinVar .returns false .rollback) faultCtx).2.heap = 1 ∧
      (pinRun (pinVar .returns false .rollback) faultCtx).2.ctl = .done (.faulted []) ∧
      permitH 1 (init pinFrame faultCtx).heap = 1 := by
  decide

/-- The same run through the reference cell: one entry and a spent root. -/
theorem reference_fault_spends :
    acceptedEntries 1 (pinRun (pinVar .returns false .reference) faultCtx).1 = 1 ∧
      permitH 1 (pinRun (pinVar .returns false .reference) faultCtx).2.heap = 0 := by
  decide

/-- Force a suspension whose force body loops. -/
def loopCtx : Code := .seq (.make .loop (.lit 0) [] true true) (.req .force 0)

/-- The loop program has an infinite run. -/
theorem loop_infRun : InfRun (pinVar .returns false .reference)
    (iter (pinVar .returns false .reference) (init pinFrame loopCtx)) :=
  iter_infRun_of_cycle _ _ 5 (l := some .tau) (by decide) (by decide)

/-- The diverging body counts once: a prefix of the infinite run has one accepted entry, and
by `infRun_acceptedEntries_le_one` every prefix has at most one. -/
theorem loop_entered_once :
    acceptedEntries 1 ((List.range 20).map
        (iter (pinVar .returns false .reference) (init pinFrame loopCtx))) = 1 ∧
      ∀ n, acceptedEntries 1 ((List.range n).map
        (iter (pinVar .returns false .reference) (init pinFrame loopCtx))) ≤ 1 :=
  ⟨by decide, infRun_acceptedEntries_le_one loop_infRun 1⟩

end Minerva.Affect.OnceRootEntry

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceRootEntry.isAccepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.isAccepted

/-- info: 'Minerva.Affect.OnceRootEntry.isAccepted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.isAccepted_iff

/-- info: 'Minerva.Affect.OnceRootEntry.enter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.enter

/-- info: 'Minerva.Affect.OnceRootEntry.accepted_enters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.accepted_enters

/-- info: 'Minerva.Affect.OnceRootEntry.permitH' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_append

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_set' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_set

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_set_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_set_ne

/-- info: 'Minerva.Affect.OnceRootEntry.heap_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.heap_cases

/-- info: 'Minerva.Affect.OnceRootEntry.permit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permit

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_le_one

/-- info: 'Minerva.Affect.OnceRootEntry.permit_le_permitH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permit_le_permitH

/-- info: 'Minerva.Affect.OnceRootEntry.permit_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permit_le_one

/-- info: 'Minerva.Affect.OnceRootEntry.done_absorbing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.done_absorbing

/-- info: 'Minerva.Affect.OnceRootEntry.isAccepted_done' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.isAccepted_done

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_step

/-- info: 'Minerva.Affect.OnceRootEntry.permit_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permit_step

/-- info: 'Minerva.Affect.OnceRootEntry.Run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Run

/-- info: 'Minerva.Affect.OnceRootEntry.acceptedEntries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.acceptedEntries

/-- info: 'Minerva.Affect.OnceRootEntry.acceptedEntries_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.acceptedEntries_cons

/-- info: 'Minerva.Affect.OnceRootEntry.Run.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Run.snoc

/-- info: 'Minerva.Affect.OnceRootEntry.Run.done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Run.done

/-- info: 'Minerva.Affect.OnceRootEntry.acceptedEntries_add_permit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.acceptedEntries_add_permit_le

/-- info: 'Minerva.Affect.OnceRootEntry.acceptedEntries_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.acceptedEntries_le_one

/-- info: 'Minerva.Affect.OnceRootEntry.used_root_never_entered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.used_root_never_entered

/-- info: 'Minerva.Affect.OnceRootEntry.acceptedEntries_add_permitH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.acceptedEntries_add_permitH

/-- info: 'Minerva.Affect.OnceRootEntry.Spent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Spent

/-- info: 'Minerva.Affect.OnceRootEntry.permitH_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.permitH_eq_zero_iff

/-- info: 'Minerva.Affect.OnceRootEntry.exactly_once_iff_spent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.exactly_once_iff_spent

/-- info: 'Minerva.Affect.OnceRootEntry.InfRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.InfRun

/-- info: 'Minerva.Affect.OnceRootEntry.InfRun.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.InfRun.prefix

/-- info: 'Minerva.Affect.OnceRootEntry.infRun_acceptedEntries_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.infRun_acceptedEntries_le_one

/-- info: 'Minerva.Affect.OnceRootEntry.path_acceptedEntries_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.path_acceptedEntries_le_one

/-- info: 'Minerva.Affect.OnceRootEntry.guard_refusal_keeps_permission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.guard_refusal_keeps_permission

/-- info: 'Minerva.Affect.OnceRootEntry.refusal_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.refusal_step

/-- info: 'Minerva.Affect.OnceRootEntry.CellsOk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.CellsOk

/-- info: 'Minerva.Affect.OnceRootEntry.root_set_spent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.root_set_spent

/-- info: 'Minerva.Affect.OnceRootEntry.cellOk_set_spent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.cellOk_set_spent

/-- info: 'Minerva.Affect.OnceRootEntry.cellsOk_set_spent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.cellsOk_set_spent

/-- info: 'Minerva.Affect.OnceRootEntry.Retries' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Retries

/-- info: 'Minerva.Affect.OnceRootEntry.RootRefusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.RootRefusal

/-- info: 'Minerva.Affect.OnceRootEntry.Dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Dispatch

/-- info: 'Minerva.Affect.OnceRootEntry.Dispatching' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.Dispatching

/-- info: 'Minerva.Affect.OnceRootEntry.dispatch_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.dispatch_step

/-- info: 'Minerva.Affect.OnceRootEntry.survivor_erases_to_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.survivor_erases_to_root

/-- info: 'Minerva.Affect.OnceRootEntry.trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.trace

/-- info: 'Minerva.Affect.OnceRootEntry.trace_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.trace_run

/-- info: 'Minerva.Affect.OnceRootEntry.iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.iter

/-- info: 'Minerva.Affect.OnceRootEntry.iter_infRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.iter_infRun

/-- info: 'Minerva.Affect.OnceRootEntry.iter_infRun_of_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.iter_infRun_of_cycle

/-- info: 'Minerva.Affect.OnceRootEntry.pinFrame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.pinFrame

/-- info: 'Minerva.Affect.OnceRootEntry.pinVar' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.pinVar

/-- info: 'Minerva.Affect.OnceRootEntry.pinRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.pinRun

/-- info: 'Minerva.Affect.OnceRootEntry.aliasForceCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.aliasForceCtx

/-- info: 'Minerva.Affect.OnceRootEntry.alias_force_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.alias_force_once

/-- info: 'Minerva.Affect.OnceRootEntry.forceDiscardCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.forceDiscardCtx

/-- info: 'Minerva.Affect.OnceRootEntry.force_discard_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.force_discard_once

/-- info: 'Minerva.Affect.OnceRootEntry.guardTwiceCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.guardTwiceCtx

/-- info: 'Minerva.Affect.OnceRootEntry.early_used_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.early_used_refusal

/-- info: 'Minerva.Affect.OnceRootEntry.reference_guard_refusal_retries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.reference_guard_refusal_retries

/-- info: 'Minerva.Affect.OnceRootEntry.faultCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.faultCtx

/-- info: 'Minerva.Affect.OnceRootEntry.rollback_revives_after_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.rollback_revives_after_entry

/-- info: 'Minerva.Affect.OnceRootEntry.reference_fault_spends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.reference_fault_spends

/-- info: 'Minerva.Affect.OnceRootEntry.loopCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.loopCtx

/-- info: 'Minerva.Affect.OnceRootEntry.loop_infRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.loop_infRun

/-- info: 'Minerva.Affect.OnceRootEntry.loop_entered_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceRootEntry.loop_entered_once

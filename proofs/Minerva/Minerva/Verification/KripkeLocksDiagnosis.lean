import Kripke.LocksDiagnosis
import Minerva.Verification.KripkeLocks

/-!
# Lock diagnoses as wait cycles and leaks

Reads the result of the generated `diagnose` on an encoded state in the vocabulary of
`Minerva.Process.Deadlock.Locks`.

* `diagnose_cycle`: a returned cycle is a sequence of wait-for edges of the decoded
  state, in order and closed, so the decoded state has a `Locks.WaitCycle`.
* `diagnose_leak`: a returned leak names a waiter at an acquire of a lock whose holder
  has finished. `diagnose_leak_unbalanced`: at a state reachable from the root, such a
  leak refutes `Locks.Balanced`.
* `diagnose_complete`: at a reachable stuck state of accepted programs, `diagnose`
  returns a diagnosis. Every unfinished thread waits for a held lock
  (`Locks.Tracks.waits`), and the walk visits each thread at most once.
* `stuck_diagnosed`: a `Stuck` run gives a diagnosis of the last trace state.

Not claimed: at a state that is not reachable from the root, a missing diagnosis
establishes nothing; a returned diagnosis is still sound.
-/

namespace Minerva.Verification.KripkeLocksDiagnosis

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Process.Deadlock
open Minerva.Verification.KripkeLocks
open Kripke.Locks (Valid Built Finished Moves)
open Kripke.LocksDiagnosis (waitsRef Closed Explains AllWait Stalled Enabled)

variable {p : deadlock.Programs}

/-- Thread `i` waits at an acquire of lock `l`, which thread `j` holds. -/
def WaitsVia (σ : Locks.State Std.U16 (Thread p)) (i : Thread p) (l : Std.U16)
    (j : Thread p) : Prop :=
  ∃ rest, σ.program i = .acquire l :: rest ∧ σ.holder l = some j

/-- Edge `e` of the model waits for the waiter of edge `e'` in the decoded state. -/
def EdgeTo (σ : Locks.State Std.U16 (Thread p)) (e e' : deadlock.WaitEdge) : Prop :=
  ∃ i j : Thread p, i.val = e.waiter.val ∧ j.val = e'.waiter.val ∧ WaitsVia σ i e.lock j

/-- A wait through a named lock is a wait-for edge. -/
theorem WaitsVia.waitsFor {σ : Locks.State Std.U16 (Thread p)} {i j : Thread p} {l : Std.U16}
    (h : WaitsVia σ i l j) : Locks.WaitsFor σ i j :=
  let ⟨rest, hp, hh⟩ := h
  ⟨l, rest, hp, hh⟩

/-- A wait edge of the generated state is a wait-for edge of the decoded state. -/
theorem waitsRef_waitsVia {s : deadlock.LockState} {w : ℕ} {l : Std.U16}
    {o : deadlock.ThreadId} (h : waitsRef p.threads.val s w = some (l, o))
    (ho : o.val < p.threads.val.length) :
    ∃ hw : w < p.threads.val.length, WaitsVia (decode p s) ⟨w, hw⟩ l ⟨o.val, ho⟩ := by
  have hw := Kripke.LocksDiagnosis.waitsRef_lt h
  refine ⟨hw, ?_⟩
  unfold waitsRef at h
  cases hops : p.threads.val[w]? with
  | none => rw [hops] at h; cases h
  | some ops =>
    rw [hops] at h
    cases hq : s.next.val[w]? with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      dsimp only at h
      cases hop : ops.val[q.val]? with
      | none => rw [hop] at h; cases h
      | some op =>
        rw [hop] at h
        cases op with
        | Release l' => cases h
        | Acquire l' =>
          dsimp only at h
          cases hh : s.holder.val[l'.val]? with
          | none => rw [hh] at h; cases h
          | some hd =>
            rw [hh] at h
            cases hd with
            | Free => cases h
            | Held o' =>
              cases h
              have hlt : q.val < ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
              refine ⟨(program p ⟨w, hw⟩).drop (q.val + 1), ?_, ?_⟩
              · rw [decode_program ⟨w, hw⟩ hq, program_eq hops,
                  List.drop_eq_getElem_cons (by simpa using hlt)]
                simp [(List.getElem?_eq_some_iff.mp hop).2, opOf]
              · show (s.holder.val[l.val]?).bind (holderOf p) = _
                rw [hh]
                exact holderOf_held ho

/-- A finished thread has an empty decoded program. -/
theorem finished_empty {s : deadlock.LockState} {o : ℕ}
    (h : Finished p.threads.val s.next.val o) :
    ∃ ho : o < p.threads.val.length, (decode p s).program ⟨o, ho⟩ = [] := by
  obtain ⟨ops, q, hops, hq, heq⟩ := h
  have ho : o < p.threads.val.length := (List.getElem?_eq_some_iff.mp hops).1
  refine ⟨ho, ?_⟩
  rw [decode_program ⟨o, ho⟩ hq, program_eq hops, List.drop_eq_nil_iff, List.length_map]
  omega

/-- A returned cycle is a closed sequence of wait-for edges of the decoded state, so the
decoded state has a wait-for cycle. -/
theorem diagnose_cycle {locks : Std.Usize} {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {σ : Locks.State Std.U16 (Thread p)} (henc : Encodes p s σ) {wc : deadlock.WaitCycle}
    (h : deadlock.diagnose p s = ok (some (.Cycle wc))) :
    Locks.WaitCycle σ ∧ ∃ hlen : 0 < wc.edges.val.length,
      (∀ k (hk : k + 1 < wc.edges.val.length),
        EdgeTo σ wc.edges.val[k] wc.edges.val[k + 1]) ∧
      EdgeTo σ (wc.edges.val[wc.edges.val.length - 1]'(by omega)) wc.edges.val[0] := by
  obtain ⟨-, rfl⟩ := henc
  have hb := built_of_new p built
  obtain ⟨r, hr, hexp, -⟩ := Kripke.LocksDiagnosis.diagnose_spec p s hb.valid.threads
  rw [h] at hr
  cases ok.inj hr
  obtain ⟨hpos, hstep, hlast⟩ := hexp
  have hlt : ∀ k (hk : k < wc.edges.val.length),
      wc.edges.val[k].waiter.val < p.threads.val.length := by
    intro k hk
    rcases Nat.lt_or_ge (k + 1) wc.edges.val.length with h' | h'
    · exact Kripke.LocksDiagnosis.waitsRef_lt (hstep k h')
    · have : k = wc.edges.val.length - 1 := by omega
      subst this
      exact Kripke.LocksDiagnosis.waitsRef_lt hlast
  have edge : ∀ {e e' : deadlock.WaitEdge} {k' : ℕ} (hk' : k' < wc.edges.val.length),
      wc.edges.val[k'] = e' → waitsRef p.threads.val s e.waiter.val = some (e.lock, e'.waiter) →
      EdgeTo (decode p s) e e' := by
    intro e e' k' hk' he' hw
    have ho : e'.waiter.val < p.threads.val.length := he' ▸ hlt k' hk'
    obtain ⟨hw', hvia⟩ := waitsRef_waitsVia hw ho
    exact ⟨_, _, rfl, rfl, hvia⟩
  have hsteps : ∀ k (hk : k + 1 < wc.edges.val.length),
      EdgeTo (decode p s) wc.edges.val[k] wc.edges.val[k + 1] :=
    fun k hk => edge hk rfl (hstep k hk)
  have hclose : EdgeTo (decode p s) (wc.edges.val[wc.edges.val.length - 1]'(by omega))
      wc.edges.val[0] :=
    edge hpos rfl hlast
  refine ⟨?_, hpos, hsteps, hclose⟩
  -- The first waiter reaches every waiter, and the last edge closes the cycle.
  let t : ∀ k, k < wc.edges.val.length → Thread p :=
    fun k hk => ⟨wc.edges.val[k].waiter.val, hlt k hk⟩
  have reach : ∀ k (hk : k < wc.edges.val.length),
      Relation.ReflTransGen (Locks.WaitsFor (decode p s)) (t 0 hpos) (t k hk) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      obtain ⟨i, j, hi, hj, hvia⟩ := hsteps k hk
      have hi' : i = t k (by omega) := Fin.ext hi
      have hj' : j = t (k + 1) hk := Fin.ext hj
      rw [hi', hj'] at hvia
      exact (ih (by omega)).tail hvia.waitsFor
  obtain ⟨i, j, hi, hj, hvia⟩ := hclose
  have hi' : i = t (wc.edges.val.length - 1) (by omega) := Fin.ext hi
  have hj' : j = t 0 hpos := Fin.ext hj
  rw [hi', hj'] at hvia
  exact ⟨t 0 hpos, Relation.TransGen.tail' (reach _ _) hvia.waitsFor⟩

/-- A returned leak names a waiter at an acquire of a lock whose holder has finished. -/
theorem diagnose_leak {locks : Std.Usize} {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {σ : Locks.State Std.U16 (Thread p)} (henc : Encodes p s σ)
    {w o : deadlock.ThreadId} {l : Std.U16}
    (h : deadlock.diagnose p s = ok (some (.Leak w l o))) :
    ∃ i j : Thread p, i.val = w.val ∧ j.val = o.val ∧ WaitsVia σ i l j ∧ σ.program j = [] := by
  obtain ⟨-, rfl⟩ := henc
  have hb := built_of_new p built
  obtain ⟨r, hr, hexp, -⟩ := Kripke.LocksDiagnosis.diagnose_spec p s hb.valid.threads
  rw [h] at hr
  cases ok.inj hr
  obtain ⟨hw, hfin⟩ := hexp
  obtain ⟨ho, hempty⟩ := finished_empty hfin
  obtain ⟨hw', hvia⟩ := waitsRef_waitsVia hw ho
  exact ⟨_, _, rfl, rfl, hvia, hempty⟩

/-- At a state reachable from the root, a returned leak refutes `Balanced`: a finished
thread still holds a lock. -/
theorem diagnose_leak_unbalanced {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {σ : Locks.State Std.U16 (Thread p)} (henc : Encodes p s σ)
    (hreach : Locks.system.Reach (Locks.root (program p)) σ)
    {w o : deadlock.ThreadId} {l : Std.U16}
    (h : deadlock.diagnose p s = ok (some (.Leak w l o))) :
    ¬Locks.Balanced (program p) := by
  intro bal
  obtain ⟨i, j, -, -, ⟨rest, -, hheld⟩, hempty⟩ := diagnose_leak built henc h
  exact (Locks.tracks_of_reach hreach).not_holder_of_finished bal hempty l hheld

/-- At a reachable stuck state of accepted programs, `diagnose` returns a diagnosis. -/
theorem diagnose_complete {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {σ : Locks.State Std.U16 (Thread p)} (henc : Encodes p s σ)
    (hreach : Locks.system.Reach (Locks.root (program p)) σ)
    (hstuck : Stuck Locks.system Locks.Final σ) :
    ∃ d, deadlock.diagnose p s = ok (some d) := by
  obtain ⟨hs, rfl⟩ := henc
  have hb := built_of_new p built
  have hv := hb.valid
  obtain ⟨r, hr, -, hcomplete⟩ := Kripke.LocksDiagnosis.diagnose_spec p s hv.threads
  have hterm := (Locks.terminal_iff _).mp hstuck.1
  -- A thread that is not finished has a nonempty decoded program.
  have unfinished : ∀ t (ht : t < p.threads.val.length),
      ¬Finished p.threads.val s.next.val t → (decode p s).program ⟨t, ht⟩ ≠ [] := by
    intro t ht hnf hnil
    have hst : t < s.next.val.length := by rw [hs.shaped.next]; exact ht
    have hops := List.getElem?_eq_getElem ht
    have hq := List.getElem?_eq_getElem hst
    rw [decode_program ⟨t, ht⟩ hq, program_eq hops, List.drop_eq_nil_iff,
      List.length_map] at hnil
    exact hnf ⟨_, _, hops, hq, le_antisymm (hs.shaped.within t hst ht) hnil⟩
  have stalled : Stalled p.threads.val s := by
    refine ⟨?_, fun i hi hen => ?_⟩
    · by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply hstuck.2
      intro i
      obtain ⟨ops, q, hops, hq, heq⟩ := hall i.val i.isLt
      rw [decode_program i hq, program_eq hops, List.drop_eq_nil_iff, List.length_map]
      omega
    · obtain ⟨ops, mv, hops, hf⟩ := hen
      obtain ⟨q, op, hq, hop, -, hrest⟩ := (Kripke.Locks.fireRef_some _ _ _ _).mp hf
      have hlen := hv.length _ (List.mem_of_getElem? hops)
      have hfit : q.val + 1 ≤ U16.max := by
        have := (List.getElem?_eq_some_iff.mp hop).1
        scalar_tac
      obtain ⟨t, hm⟩ : ∃ t, Moves p s i t := by
        cases op with
        | Acquire l =>
          exact Kripke.Locks.moves_exists p s i hops hq hop hfit hrest.1
        | Release l =>
          exact Kripke.Locks.moves_exists p s i hops hq hop hfit hrest.1
      have := moves_fire hv hi hm
      rw [hterm] at this
      cases this
  have allWait : AllWait p.threads.val s := by
    intro t ht hnf
    obtain ⟨j, l, rest, hprog, hheld⟩ :=
      (Locks.tracks_of_reach hreach).waits (validate_wf built) hstuck.1 (unfinished t ht hnf)
    have hst : t < s.next.val.length := by rw [hs.shaped.next]; exact ht
    have hops := List.getElem?_eq_getElem ht
    have hq := List.getElem?_eq_getElem hst
    rw [decode_program ⟨t, ht⟩ hq, program_eq hops] at hprog
    obtain ⟨op, hop, hopl⟩ := drop_map_cons hprog
    have hacq := opOf_lock.1 hopl
    subst hacq
    have hmem := List.getElem_mem ht
    have hl : l.val < s.holder.val.length := by
      rw [hs.shaped.holder]
      exact hv.ranged _ hmem _ (List.mem_of_getElem? hop)
    have hh := List.getElem?_eq_getElem hl
    have hsome : holderOf p s.holder.val[l.val] = some j := by
      have : (decode p s).holder l = (s.holder.val[l.val]?).bind (holderOf p) := rfl
      rw [this, hh] at hheld
      exact hheld
    obtain ⟨o, ho, hov⟩ := holderOf_eq_some hsome
    refine ⟨l, o, ?_, by rw [hov]; exact j.isLt⟩
    unfold waitsRef
    rw [hops, hq]
    dsimp only
    rw [hop]
    dsimp only
    rw [hh, ho]
  have hne := hcomplete stalled allWait
  cases r with
  | none => exact absurd rfl hne
  | some d => exact ⟨d, hr⟩

/-- A stuck run: `diagnose` returns a diagnosis of the last state of the trace. -/
theorem stuck_diagnosed {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {limits : kripke.Limits}
    {refusal : deadlock.Unfinished}
    {trace : kripke.Trace deadlock.LockState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.check_locks p limits = ok (.Stuck refusal trace stats)) :
    ∃ d, deadlock.diagnose p (Kripke.lastState trace.initial trace.steps.val) = ok (some d) := by
  obtain ⟨σ, hreach, hstuck, henc, -⟩ := stuck_reachable built run
  exact diagnose_complete built henc hreach hstuck

end Minerva.Verification.KripkeLocksDiagnosis

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.WaitsVia.waitsFor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.WaitsVia.waitsFor

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.waitsRef_waitsVia' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.waitsRef_waitsVia

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.finished_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.finished_empty

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.diagnose_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.diagnose_cycle

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.diagnose_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.diagnose_leak

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.diagnose_leak_unbalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.diagnose_leak_unbalanced

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.diagnose_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.diagnose_complete

/-- info: 'Minerva.Verification.KripkeLocksDiagnosis.stuck_diagnosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksDiagnosis.stuck_diagnosed

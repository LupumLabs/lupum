import Minerva.Affect.OnceEta

set_option autoImplicit false

/-!
# Operational eta: premise pins

Each pin runs a marked context `K` and its erasure `K.erase` on the machine of
`Minerva.Affect.OnceEta` and compares the observations: the erased final configuration, the
public events and a halt flag (`observe`). The reference variant agrees on every context
(`eta_obs`; the pins check it again by `decide`). Each other variant breaks one premise and a
context separates it.

* Alias (E1 of the audit, P1). With aliased registers and a discard guard that rejects, the
  early-commit wrapper refuses the second discard at the cell as used (reason 1)
  (`early_alias_separates`); the late-commit wrapper agrees (`late_alias_agrees`), and so does
  the reference cell.
* Rollback (E2 of the audit, P4 and P5). A wrapper that revives its root after an unstranded
  fault separates by `force [-]` under `returns` only (`rollback_flat_returns`,
  `rollback_flat_strands`, `rollback_flat_strandsAll`). The nested witness, an outer suspension
  whose force body forces the captured suspension, closes its own label and faults, separates
  under all three policies (`rollback_nested`).
* Cached generation (E4 of the audit). A wrapper that copies the generation at construction
  goes stale after a re-key through it (`cached_separates`); the reference reads through the
  root and agrees.
* G1. A wrapper that advances the root generation at construction is seen by a generation
  read (`bump_separates`). `g1` is the trilemma: no denotation that is adequate for the
  observation gives the two programs one value (`g1_bump`).
* Nested capture (E4b, Decision II(a)). Each nested class is a program from the
  cell-free `frame`, so `eta_obs` covers it; one pin per class (`nested_force_agrees`,
  `nested_discard_agrees`, `nested_move_agrees`, `nested_return_agrees`,
  `nested_recapture_agrees`, `nested_rewrap_agrees`, `nested_fault_agrees`,
  `nested_branch_agrees`).
* Ordinary wrapper (E4b, Decision III(c)). The literal two-closure wrapper differs
  from `ret 0` for the full interface: the close witness at the event word
  (`wrapper_close_separates`), a generation read (`wrapper_gen_separates`), a later label
  (`wrapper_label_separates`), `strandsAll` (`wrapper_strandsAll_separates`) and a spent entry
  that keeps its captured owner (`wrapper_spent_separates`).
* Used construction (F3a of O42). A `make` whose suspension is then forced differs from
  its inlined body: by a later label (`used_make_label_separates`) and by `lit k; close` on the
  allocated label (`used_make_fabrication_separates`). Bodies that allocate a different number
  of times internally agree on the ground observation and separate by `lit k; close`
  (`allocation_count_separates`); with equal counts the pinned contexts agree
  (`allocation_count_agrees`). So a ground tree must record allocation counts or carry labels.
* Loop. Forcing a wrapper of a looping suspension diverges silently, as the source does
  (`loop_diverges`).
* Absorbing finality and the heap view. An allocation made before a refusal is unobservable
  (`absorbing_hides_count`); under `returns` the open set is never read, under `strands` a
  fault reads it (`open_set_dead_under_returns`); the end control shows owner labels
  (`owner_label_observed`) and the label base (`label_base_matters`).

The pins use small closed contexts with one frame label. They are decided by kernel
evaluation of the step function with a fixed fuel; `observe` records whether the run halted.
The fuelled run `runT` is defined in `OnceEta`, under this namespace, so that `OnceTree` states
its lemmas without importing the pins.
-/

namespace Minerva.Affect.OnceEta.Examples

open MinervaOrder.Spine
open Minerva.Transition.InfiniteRecording
open Minerva.Transition.RankedProjection
open Minerva.Affect.OnceEta

/-! ## Observation -/

/-- The observation of a program over a heap: erased endpoint, events, halted. -/
def observe (V : Variant) (F : List Entry) (K : Code) : Cfg × List Nat × Bool :=
  let r := runT V 200 (init F K) []
  (qerase r.1, r.2, (step V r.1).isNone)

/-- A variant with policy `P`, aliasing `share` and mode `m`. -/
def var (P : Policy) (share : Bool) (m : Mode) : Variant := ⟨P, share, m⟩

/-- One open frame label. -/
def frame : List Entry := [⟨0, true, true, true, true, .lit 0, .lit 0, []⟩]

/-- The frame holds no cell owner. -/
theorem frame_ok : ∀ e ∈ frame, ∀ v ∈ e.env, v.Ok 0 := by
  intro e he v hv
  simp only [frame, List.mem_singleton] at he
  subst he
  exact absurd hv List.not_mem_nil

/-- A suspension with bodies `f`, `g`, no capture and guards `fOk`, `dOk`. -/
def susp (f g : Code) (fOk dOk : Bool) : Code := .make f g [] fOk dOk

/-! ## Alias and commit time -/

/-- Make a suspension whose discard guard rejects, wrap it, discard the wrapper twice. -/
def aliasCtx : Code :=
  .seq (susp (.lit 0) (.lit 0) true false)
    (.seq (.fwd 0) (.seq (.req .discard 0) (.req .discard 1)))

/-- With aliasing, the early-commit wrapper refuses the second discard at the cell as used
(reason 1). -/
theorem early_alias_separates :
    observe (var .returns true .early) frame aliasCtx ≠
      observe (var .returns true .early) frame aliasCtx.erase := by decide

/-- With aliasing, the late-commit wrapper agrees on the same context. -/
theorem late_alias_agrees :
    observe (var .returns true .late) frame aliasCtx =
      observe (var .returns true .late) frame aliasCtx.erase := by decide

/-- With aliasing, the reference cell agrees: it has no private commit state. -/
theorem reference_alias_agrees :
    observe (var .returns true .reference) frame aliasCtx =
      observe (var .returns true .reference) frame aliasCtx.erase := by decide

/-! ## Rollback -/

/-- The flat witness `force [-]`: the force body faults with its own label as footprint. -/
def flatCtx : Code :=
  .seq (susp (.fault [0]) (.lit 0) true true) (.seq (.fwd 0) (.req .force 0))

theorem rollback_flat_returns :
    observe (var .returns false .rollback) frame flatCtx ≠
      observe (var .returns false .rollback) frame flatCtx.erase := by decide

theorem rollback_flat_strands :
    observe (var .strands false .rollback) frame flatCtx =
      observe (var .strands false .rollback) frame flatCtx.erase := by decide

theorem rollback_flat_strandsAll :
    observe (var .strandsAll false .rollback) frame flatCtx =
      observe (var .strandsAll false .rollback) frame flatCtx.erase := by decide

/-- The nested witness: the outer force body forces the captured suspension, closes its own
label and faults with that label as footprint; the hole wraps the outer suspension. -/
def nestedCtx : Code :=
  .seq (susp (.seq (.close 0) (.lit 0)) (.lit 0) true true)
    (.seq (.make (.seq (.req .force 1) (.seq (.close 1) (.fault [2]))) (.lit 0) [0] true true)
      (.seq (.fwd 0) (.req .force 0)))

theorem rollback_nested (P : Policy) :
    observe (var P false .rollback) frame nestedCtx ≠
      observe (var P false .rollback) frame nestedCtx.erase := by
  cases P <;> decide

/-! ## Cached generation and G1 -/

/-- Wrap, re-key through the wrapper, force the wrapper. -/
def cachedCtx : Code :=
  .seq (susp (.lit 0) (.lit 0) true true)
    (.seq (.fwd 0) (.seq (.rekey 0) (.req .force 1)))

theorem cached_separates :
    observe (var .returns false .cached) frame cachedCtx ≠
      observe (var .returns false .cached) frame cachedCtx.erase := by decide

theorem reference_cached_agrees :
    observe (var .returns false .reference) frame cachedCtx =
      observe (var .returns false .reference) frame cachedCtx.erase := by decide

/-- Wrap and read the generation. -/
def genCtx : Code := .seq (susp (.lit 0) (.lit 0) true true) (.seq (.fwd 0) (.gen 0))

theorem bump_separates :
    observe (var .returns false .bump) frame genCtx ≠
      observe (var .returns false .bump) frame genCtx.erase := by decide

theorem reference_gen_agrees :
    observe (var .returns false .reference) frame genCtx =
      observe (var .returns false .reference) frame genCtx.erase := by decide

/-- Trilemma G1: an adequate denotation cannot equate two programs that an observation
separates. -/
theorem g1 {D O : Type} (den : Code → D) (obs : Code → O)
    (adequate : ∀ p q, den p = den q → obs p = obs q) {p q : Code} (sep : obs p ≠ obs q) :
    den p ≠ den q :=
  fun h => sep (adequate p q h)

/-- G1 instance: under a generation-advancing wrapper, no denotation adequate for the
observation equates the wrapped and the direct program. -/
theorem g1_bump {D : Type} (den : Code → D)
    (adequate : ∀ p q, den p = den q →
      observe (var .returns false .bump) frame p = observe (var .returns false .bump) frame q) :
    den genCtx ≠ den genCtx.erase :=
  g1 den _ adequate bump_separates

/-! ## Reference agreement on the separating contexts -/

theorem reference_flat_agrees (P : Policy) :
    observe (var P false .reference) frame flatCtx =
      observe (var P false .reference) frame flatCtx.erase := by
  cases P <;> decide

theorem reference_nested_agrees (P : Policy) :
    observe (var P false .reference) frame nestedCtx =
      observe (var P false .reference) frame nestedCtx.erase := by
  cases P <;> decide

/-! ## Explicit loop -/

/-- Force a wrapper of a suspension whose force body loops. -/
def loopCtx : Code := .seq (susp .loop (.lit 0) true true) (.seq (.fwd 0) (.req .force 0))

/-- Follow the step function. -/
def iter (V : Variant) : Nat → Cfg → Cfg
  | 0, c => c
  | n + 1, c =>
      match step V c with
      | some (_, c') => iter V n c'
      | none => c

theorem iter_fixed {V : Variant} {c : Cfg} (h : step V c = some (some .tau, c)) (n : Nat) :
    iter V n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, h, ih]

theorem iter_halt {V : Variant} {c : Cfg} (h : step V c = none) (n : Nat) : iter V n c = c := by
  cases n <;> simp [iter, h]

theorem iter_add (V : Variant) (m n : Nat) (c : Cfg) :
    iter V (m + n) c = iter V n (iter V m c) := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      rw [Nat.succ_add]
      cases h : step V c with
      | none => simp only [iter, h]; exact (iter_halt h n).symm
      | some q => simp only [iter, h]; exact ih q.2

/-- The source configuration at which the loop body runs. -/
def loopAt (P : Policy) : Cfg := iter (var P false .reference) 8 (init frame loopCtx.erase)

theorem loopAt_step (P : Policy) :
    step (var P false .reference) (loopAt P) = some (some .tau, loopAt P) := by
  cases P <;> decide

theorem iter_loop (P : Policy) (m : Nat) :
    iter (var P false .reference) (8 + m) (init frame loopCtx.erase) = loopAt P := by
  rw [iter_add]
  exact iter_fixed (loopAt_step P) m

theorem source_steps (P : Policy) (n : Nat) :
    step (var P false .reference) (iter (var P false .reference) n (init frame loopCtx.erase)) =
      some (some .tau, iter (var P false .reference) (n + 1) (init frame loopCtx.erase)) := by
  match n with
  | 0 => cases P <;> decide
  | 1 => cases P <;> decide
  | 2 => cases P <;> decide
  | 3 => cases P <;> decide
  | 4 => cases P <;> decide
  | 5 => cases P <;> decide
  | 6 => cases P <;> decide
  | 7 => cases P <;> decide
  | m + 8 =>
      rw [show m + 8 = 8 + m by omega, iter_loop, show 8 + m + 1 = 8 + (m + 1) by omega,
        iter_loop]
      exact loopAt_step P

/-- The source run of the erased loop context. -/
def sourceRun (P : Policy) :
    (source (var P false .reference)).InfiniteRun (init frame loopCtx.erase) where
  state n := iter (var P false .reference) n (init frame loopCtx.erase)
  start := rfl
  next n := ⟨.tau, source_steps P n⟩

/-- Every source label is silent. -/
def sourceRecording (P : Policy) : Recording (sourceRun P) where
  label _ := .tau
  step n := source_steps P n

/-- The wrapper of a looping suspension diverges with no public event, as the source does. -/
theorem loop_diverges (P : Policy) :
    Diverges (concrete (var P false .reference)) (loudAdmin Lab.loud)
      ⟨init frame loopCtx, init_wf frame_ok loopCtx⟩ := by
  have h := ((eta_obs (V := var P false .reference) rfl frame_ok loopCtx).2.2.2.2 Lab.loud).2
  have hmap : frame.map (Entry.erase []) = frame := by decide
  rw [hmap] at h
  exact h ⟨sourceRun P, sourceRecording P, 0, fun _ _ => rfl⟩

/-! ## Nested capture (Decision II(a))

Each class of nested capture is a program from the cell-free `frame`, so `eta_obs` covers it.
The pins check the agreement again by `decide` for every policy and register discipline, and
pin the erased result to show that the run reaches the class. The common prefix makes an
inner suspension with bodies `lit 17` and `lit 23`, wraps it (`fwd`), captures the wrapper in an
outer suspension with body `B` at both ports and requests the outer suspension. In `B`,
register 0 is the outer label and register 1 is the captured wrapper. -/

/-- The common prefix: inner discard guard `dOk`, outer body `B`, outer port `p`, then
`client` with the outer result in register 0. -/
def outerCtx (dOk : Bool) (B : Code) (p : Port) (client : Code) : Code :=
  .seq (susp (.lit 17) (.lit 23) true dOk)
    (.seq (.fwd 0) (.seq (.make B B [0] true true) (.seq (.req p 0) client)))

/-- Inner force: the outer body forces the captured wrapper. -/
theorem nested_force_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame (outerCtx true (.req .force 1) .force (.ret 0)) =
      observe (var P share .reference) frame
        (outerCtx true (.req .force 1) .force (.ret 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx true (.req .force 1) .force (.ret 0))).1.ctl = .val (.nat 17) := by
  cases P <;> cases share <;> decide

/-- Inner discard with a closed guard: the inner entry refuses with reason 0, and the survivor
erases to the inner root. -/
theorem nested_discard_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame (outerCtx false (.req .discard 1) .discard (.ret 0)) =
      observe (var P share .reference) frame
        (outerCtx false (.req .discard 1) .discard (.ret 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx false (.req .discard 1) .discard (.ret 0))).1.ctl =
        .val (.inr (.pair (.nat 0) (.own (.ord 1)))) := by
  cases P <;> cases share <;> decide

/-- Move: the outer body moves the wrapper through a result slot, then forces it. -/
theorem nested_move_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame
        (outerCtx true (.seq (.ret 1) (.req .force 0)) .force (.ret 0)) =
      observe (var P share .reference) frame
        (outerCtx true (.seq (.ret 1) (.req .force 0)) .force (.ret 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx true (.seq (.ret 1) (.req .force 0)) .force (.ret 0))).1.ctl =
        .val (.nat 17) := by
  cases P <;> cases share <;> decide

/-- Return: the outer body returns the wrapper, and the client discards it. -/
theorem nested_return_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame (outerCtx true (.ret 1) .force (.req .discard 0)) =
      observe (var P share .reference) frame
        (outerCtx true (.ret 1) .force (.req .discard 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx true (.ret 1) .force (.req .discard 0))).1.ctl = .val (.nat 23) := by
  cases P <;> cases share <;> decide

/-- The recapture body: a new suspension that captures the wrapper again. -/
def recapture : Code := .make (.req .force 1) (.req .discard 1) [1] true true

/-- Recapture: the outer body captures the wrapper in a new suspension, and the client
discards that suspension, which discards the wrapper. -/
theorem nested_recapture_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame (outerCtx true recapture .force (.req .discard 0)) =
      observe (var P share .reference) frame
        (outerCtx true recapture .force (.req .discard 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx true recapture .force (.req .discard 0))).1.ctl = .val (.nat 23) := by
  cases P <;> cases share <;> decide

/-- Rewrap: the outer body wraps the wrapper again, then forces the second cell. -/
theorem nested_rewrap_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame
        (outerCtx true (.seq (.fwd 1) (.req .force 0)) .force (.ret 0)) =
      observe (var P share .reference) frame
        (outerCtx true (.seq (.fwd 1) (.req .force 0)) .force (.ret 0)).erase ∧
    (observe (var P share .reference) frame
      (outerCtx true (.seq (.fwd 1) (.req .force 0)) .force (.ret 0))).1.ctl =
        .val (.nat 17) := by
  cases P <;> cases share <;> decide

/-- Outer fault after inner acceptance: the inner force body closes its own label; the outer
body forces the captured wrapper, closes its own label and faults with that label as
footprint. The hole wraps the inner suspension; `nestedCtx` wraps the outer one. -/
def nestedFaultCtx : Code :=
  .seq (susp (.seq (.close 0) (.lit 0)) (.lit 0) true true)
    (.seq (.fwd 0)
      (.seq (.make (.seq (.req .force 1) (.seq (.close 1) (.fault [2]))) (.lit 0) [0] true true)
        (.req .force 0)))

/-- Outer fault after inner acceptance agrees, and the stranded labels follow the policy. -/
theorem nested_fault_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame nestedFaultCtx =
      observe (var P share .reference) frame nestedFaultCtx.erase ∧
    (observe (var P share .reference) frame nestedFaultCtx).1.ctl =
      .done (.faulted (P.strand [0] [2])) := by
  cases P <;> cases share <;> decide

/-- Hole in a branch: `case (inl 0)` wraps the inner suspension in the selected branch and
returns it in the other branch; the client forces the result. -/
def branchCtx : Code :=
  .seq (susp (.lit 17) (.lit 23) true true)
    (.seq (.lit 0) (.seq (.inl 0) (.seq (.case 0 (.fwd 3) (.ret 3)) (.req .force 0))))

/-- Hole in a branch agrees: erasure visits both branches before the run. -/
theorem nested_branch_agrees (P : Policy) (share : Bool) :
    observe (var P share .reference) frame branchCtx =
      observe (var P share .reference) frame branchCtx.erase ∧
    (observe (var P share .reference) frame branchCtx).1.ctl = .val (.nat 17) := by
  cases P <;> cases share <;> decide

/-! ## The ordinary wrapper (Decision III(c))

The literal two-closure wrapper `make (req force 1) (req discard 1) [0] true true` is not a
marked construction, so `eta_obs` does not apply to it. Each pin runs a program with the
wrapper and the same program with `ret 0` in its place, on the reference cell from the empty
heap, and shows one channel that separates them for the full interface. `bump_separates` and
`early_alias_separates` are two more channels. -/

/-- The literal ordinary wrapper of register 0. -/
def wrapper : Code := .make (.req .force 1) (.req .discard 1) [0] true true

/-- Make a suspension with bodies `lit 0`, run `W` on it, then `tail`. -/
def wrapCtx (W tail : Code) : Code := .seq (susp (.lit 0) (.lit 0) true true) (.seq W tail)

/-- `lit 1; close 0; emit 7`: close the label 1, then emit 7. -/
def closeTail : Code := .seq (.lit 1) (.seq (.close 0) (.emit 7))

/-- The close witness. The wrapper allocates label 1, so `close 0` succeeds and 7 is emitted.
With `ret 0`, label 1 is missing and the run goes to `wrong`. The event words differ. -/
theorem wrapper_close_separates (P : Policy) :
    (observe (var P false .reference) [] (wrapCtx wrapper closeTail)).2.1 = [7] ∧
    (observe (var P false .reference) [] (wrapCtx (.ret 0) closeTail)).2.1 = [] ∧
    (observe (var P false .reference) [] (wrapCtx (.ret 0) closeTail)).1.ctl = .done .wrong := by
  cases P <;> decide

/-- Make a suspension, advance its generation, run `W` on it, read the generation. -/
def genWrapCtx (W : Code) : Code :=
  .seq (susp (.lit 0) (.lit 0) true true) (.seq (.rekey 0) (.seq W (.gen 0)))

/-- The generation read. Through the wrapper it reads the wrapper's generation 0; directly it
reads the advanced generation 1 of the root. -/
theorem wrapper_gen_separates (P : Policy) :
    (observe (var P false .reference) []
      (genWrapCtx (.make (.req .force 1) (.req .discard 1) [1] true true))).1.ctl =
        .val (.nat 0) ∧
    (observe (var P false .reference) [] (genWrapCtx (.ret 1))).1.ctl = .val (.nat 1) := by
  cases P <;> decide

/-- Make a suspension whose force body returns its own label, then force it. -/
def labelTail : Code := .seq (susp (.ret 0) (.lit 0) true true) (.req .force 0)

/-- The later-label shift. The wrapper takes label 1, so a later allocation returns label 2;
directly it returns label 1. -/
theorem wrapper_label_separates (P : Policy) :
    (observe (var P false .reference) [] (wrapCtx wrapper labelTail)).1.ctl = .val (.nat 2) ∧
    (observe (var P false .reference) [] (wrapCtx (.ret 0) labelTail)).1.ctl =
      .val (.nat 1) := by
  cases P <;> decide

/-- Force the result of `W`, then fault with an empty footprint. -/
def strandTail : Code := .seq (.req .force 0) (.fault [])

/-- The `strandsAll` channel. The wrapper's bodies do not close its label, so after acceptance
the label stays open and the fault strands it. -/
theorem wrapper_strandsAll_separates :
    (observe (var .strandsAll false .reference) [] (wrapCtx wrapper strandTail)).1.ctl =
      .done (.faulted [0, 1]) ∧
    (observe (var .strandsAll false .reference) [] (wrapCtx (.ret 0) strandTail)).1.ctl =
      .done (.faulted [0]) := by
  decide

/-- A spent wrapper keeps its captured owner. After the wrapper is forced, its entry is not
live and its environment still holds the root; directly there is no such entry. -/
theorem wrapper_spent_separates (P : Policy) :
    ((observe (var P false .reference) [] (wrapCtx wrapper (.req .force 0))).1.heap[1]?.map
      (fun e => (e.live, e.env))) = some (false, [.own (.ord 0)]) ∧
    (observe (var P false .reference) [] (wrapCtx (.ret 0) (.req .force 0))).1.heap.length =
      1 := by
  cases P <;> decide

/-! ## Used construction and label fabrication (F3a of O42)

A body sees its own label as data (`reqStep` puts `nat k` in register 0), and `lit k; close`
reads whether label `k` exists. So a `make` whose suspension is then forced is not its inlined
body: the construction moves the heap length. Each pin runs on the reference cell from the
empty heap for every policy and register discipline, and states the end control. -/

/-- `make B (lit 0); req force`: construct a suspension with force body `B` and force it. -/
def usedMake (B : Code) : Code := .seq (susp B (.lit 0) true true) (.req .force 0)

/-- `lit k; close 0; emit 7`: close the fabricated label `k`, then emit 7. -/
def fabTail (k : Nat) : Code := .seq (.lit k) (.seq (.close 0) (.emit 7))

/-- The later label. The used construction takes label 0, so the later allocation of
`labelTail` returns label 1; after the inlined body it returns label 0. Both sides return the
value of `B` first. -/
theorem used_make_label_separates (P : Policy) (share : Bool) :
    (observe (var P share .reference) [] (.seq (usedMake (.lit 5)) labelTail)).1.ctl =
      .val (.nat 1) ∧
    (observe (var P share .reference) [] (.seq (.lit 5) labelTail)).1.ctl = .val (.nat 0) := by
  cases P <;> cases share <;> decide

/-- Fabrication. After the used construction label 0 exists, so `close` succeeds and 7 is
emitted; after the inlined body label 0 is missing and the run goes to `wrong`. -/
theorem used_make_fabrication_separates (P : Policy) (share : Bool) :
    (observe (var P share .reference) [] (.seq (usedMake (.lit 5)) (fabTail 0))).2.1 = [7] ∧
    (observe (var P share .reference) [] (.seq (usedMake (.lit 5)) (fabTail 0))).1.ctl =
      .val .unit ∧
    (observe (var P share .reference) [] (.seq (.lit 5) (fabTail 0))).2.1 = [] ∧
    (observe (var P share .reference) [] (.seq (.lit 5) (fabTail 0))).1.ctl = .done .wrong := by
  cases P <;> cases share <;> decide

/-! ## Internal allocation counts (Q293)

The pair below is the evidence that a ground tree for F2 must record allocation counts or
carry labels in replies. `innerMake` forces a suspension whose body allocates once more and
returns `lit 0`; `plainMake` forces a suspension whose body returns `lit 0` and allocates
nothing. `laterMake` allocates the same second label after the force, in the context. -/

/-- The label-free ground observation: end control and events. -/
def ground (V : Variant) (K : Code) : Ctl × List Nat :=
  ((observe V [] K).1.ctl, (observe V [] K).2.1)

/-- The force body allocates once: two labels in all. -/
def innerMake : Code := usedMake (.seq (susp (.lit 0) (.lit 0) true true) (.lit 0))

/-- The force body allocates nothing: one label in all. -/
def plainMake : Code := usedMake (.lit 0)

/-- The force body allocates nothing, and the context allocates once after it: two labels. -/
def laterMake : Code := .seq plainMake (.seq (susp (.lit 0) (.lit 0) true true) (.lit 0))

/-- Different internal counts. The ground observation equates `innerMake` and `plainMake`
(value `nat 0`, no event); `lit 1; close` separates them: `[7]` against `wrong`. -/
theorem allocation_count_separates (P : Policy) (share : Bool) :
    ground (var P share .reference) innerMake = ground (var P share .reference) plainMake ∧
    ground (var P share .reference) innerMake = (.val (.nat 0), []) ∧
    ground (var P share .reference) (.seq innerMake (fabTail 1)) = (.val .unit, [7]) ∧
    ground (var P share .reference) (.seq plainMake (fabTail 1)) = (.done .wrong, []) := by
  cases P <;> cases share <;> decide

/-- Equal counts. `innerMake` allocates its second label inside the body and `laterMake` in the
context. The ground observation agrees under the bare program, under `lit k; close` for every
`k < 4` and under the later label of `labelTail` (label 2). The pin covers these contexts only,
within the fuel of `observe`; the endpoint heaps still differ in the stored bodies. -/
theorem allocation_count_agrees (P : Policy) (share : Bool) :
    ground (var P share .reference) innerMake = ground (var P share .reference) laterMake ∧
    (∀ k < 4, ground (var P share .reference) (.seq innerMake (fabTail k)) =
      ground (var P share .reference) (.seq laterMake (fabTail k))) ∧
    ground (var P share .reference) (.seq innerMake labelTail) =
      ground (var P share .reference) (.seq laterMake labelTail) ∧
    ground (var P share .reference) (.seq innerMake labelTail) = (.val (.nat 2), []) := by
  cases P <;> cases share <;> decide

/-! ## Absorbing finality and the heap view

The ground observation of a value is not a function of the heap view at every end: after an
absorbing outcome no context code runs, so an allocation made before it is unobservable
(`absorbing_hides_count`); under `returns` the open set is never read, while under `strands` a
fault reads it (`open_set_dead_under_returns`). The end control prints owner labels, so the
identity on owners in a sound relation comes from the observation (`owner_label_observed`), and
a value built after one context allocation sees a shifted label (`label_base_matters`). No
printed fully abstract model has this allocation discipline (not found, scoped search).
Nearest: Patrignani and Clarke, Computer Languages, Systems and Structures 42 (2015), Lemma 1,
Theorems 1 and 2 (numeric addresses and callbacks, a fixed public layout, no allocation; cited);
terminal writes are unobservable there too (ibid., Example 8). -/

/-- A plain port value: force and discard bodies `lit 0`, both guards open. -/
def litValue : Code := susp (.lit 0) (.lit 0) true true

/-- A port value whose force body refuses. -/
def refuseValue : Code := susp .refuse (.lit 0) true true

/-- A port value whose force body allocates once and then refuses. -/
def refuseAfterMake : Code := susp (.seq litValue .refuse) (.lit 0) true true

/-- Absorbing finality. Refusing, with or without an allocation first, gives `refused` and no
event under the request and under `lit k; close` after it; the end heaps have lengths 1 and 2. -/
theorem absorbing_hides_count (P : Policy) (share : Bool) :
    ground (var P share .reference) (.seq refuseValue (.req .force 0)) = (.done .refused, []) ∧
    ground (var P share .reference) (.seq refuseAfterMake (.req .force 0)) =
      (.done .refused, []) ∧
    ground (var P share .reference) (.seq refuseValue (.seq (.req .force 0) (fabTail 1))) =
      (.done .refused, []) ∧
    ground (var P share .reference) (.seq refuseAfterMake (.seq (.req .force 0) (fabTail 1))) =
      (.done .refused, []) ∧
    ground (var P share .reference) (.seq refuseAfterMake (.seq (.req .force 0) (fabTail 0))) =
      (.done .refused, []) ∧
    (observe (var P share .reference) [] (.seq refuseValue (.req .force 0))).1.heap.length = 1 ∧
    (observe (var P share .reference) [] (.seq refuseAfterMake (.req .force 0))).1.heap.length =
      2 := by
  cases P <;> cases share <;> decide

/-- A port value whose force body closes label 0 and returns `nat 0`. -/
def closeValue : Code := susp (.seq (.lit 0) (.seq (.close 0) (.lit 0))) (.lit 0) true true

/-- Dead open bits. Under `returns`, `litValue` and `closeValue` agree on the request and on
`fault []` after it; so they do under `strands` on `fault []`, but `lit 0; fault [0]` strands
label 0 only where it is still open. The end open sets after the request are `[0]` and `[]`. -/
theorem open_set_dead_under_returns (share : Bool) :
    ground (var .returns share .reference) (.seq litValue (.req .force 0)) = (.val (.nat 0), []) ∧
    ground (var .returns share .reference) (.seq closeValue (.req .force 0)) =
      (.val (.nat 0), []) ∧
    ground (var .strands share .reference)
        (.seq litValue (.seq (.req .force 0) (.seq (.lit 0) (.fault [0])))) =
      (.done (.faulted [0]), []) ∧
    ground (var .strands share .reference)
        (.seq closeValue (.seq (.req .force 0) (.seq (.lit 0) (.fault [0])))) =
      (.done (.faulted []), []) ∧
    ground (var .returns share .reference) (.seq litValue (.seq (.req .force 0) (.fault []))) =
      (.done (.faulted []), []) ∧
    ground (var .returns share .reference) (.seq closeValue (.seq (.req .force 0) (.fault []))) =
      (.done (.faulted []), []) ∧
    ground (var .strands share .reference) (.seq litValue (.seq (.req .force 0) (.fault []))) =
      (.done (.faulted []), []) ∧
    ground (var .strands share .reference) (.seq closeValue (.seq (.req .force 0) (.fault []))) =
      (.done (.faulted []), []) ∧
    openKeys (observe (var .strands share .reference) [] (.seq litValue (.req .force 0))).1.heap =
      [0] ∧
    openKeys (observe (var .strands share .reference) [] (.seq closeValue (.req .force 0))).1.heap =
      [] := by
  cases share <;> decide

/-- A port value whose force body allocates twice and returns register `x`: `x = 1` is the
first internal owner, `x = 0` the second. -/
def ownerValue (x : Nat) : Code := susp (.seq litValue (.seq litValue (.ret x))) (.lit 0) true true

/-- Owner labels are observed: returning the first or the second internal owner ends in
`own (ord 1)` against `own (ord 2)` under the bare request. -/
theorem owner_label_observed (P : Policy) (share : Bool) :
    ground (var P share .reference) (.seq (ownerValue 1) (.req .force 0)) =
      (.val (.own (.ord 1)), []) ∧
    ground (var P share .reference) (.seq (ownerValue 0) (.req .force 0)) =
      (.val (.own (.ord 2)), []) := by
  cases P <;> cases share <;> decide

/-- The label base matters. `litValue` and the own-label value of `labelTail` both answer
`nat 0` at label 0; built after one context allocation, `nat 0` against `nat 1`. -/
theorem label_base_matters (P : Policy) (share : Bool) :
    ground (var P share .reference) (.seq litValue (.req .force 0)) = (.val (.nat 0), []) ∧
    ground (var P share .reference) labelTail = (.val (.nat 0), []) ∧
    ground (var P share .reference) (.seq litValue (.seq litValue (.req .force 0))) =
      (.val (.nat 0), []) ∧
    ground (var P share .reference) (.seq litValue labelTail) = (.val (.nat 1), []) := by
  cases P <;> cases share <;> decide

end Minerva.Affect.OnceEta.Examples

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.Examples.observe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.observe

/-- info: 'Minerva.Affect.OnceEta.Examples.frame_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.frame_ok

/-- info: 'Minerva.Affect.OnceEta.Examples.early_alias_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.early_alias_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.late_alias_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.late_alias_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.reference_alias_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.reference_alias_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.rollback_flat_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.rollback_flat_returns

/-- info: 'Minerva.Affect.OnceEta.Examples.rollback_flat_strands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.rollback_flat_strands

/-- info: 'Minerva.Affect.OnceEta.Examples.rollback_flat_strandsAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.rollback_flat_strandsAll

/-- info: 'Minerva.Affect.OnceEta.Examples.rollback_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.rollback_nested

/-- info: 'Minerva.Affect.OnceEta.Examples.cached_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.cached_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.reference_cached_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.reference_cached_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.bump_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.bump_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.reference_gen_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.reference_gen_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.g1' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.g1

/-- info: 'Minerva.Affect.OnceEta.Examples.g1_bump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.g1_bump

/-- info: 'Minerva.Affect.OnceEta.Examples.reference_flat_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.reference_flat_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.reference_nested_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.reference_nested_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.iter_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.iter_fixed

/-- info: 'Minerva.Affect.OnceEta.Examples.iter_halt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.iter_halt

/-- info: 'Minerva.Affect.OnceEta.Examples.iter_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.iter_add

/-- info: 'Minerva.Affect.OnceEta.Examples.loopAt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.loopAt_step

/-- info: 'Minerva.Affect.OnceEta.Examples.iter_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.iter_loop

/-- info: 'Minerva.Affect.OnceEta.Examples.source_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.source_steps

/-- info: 'Minerva.Affect.OnceEta.Examples.loop_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.loop_diverges

/-- info: 'Minerva.Affect.OnceEta.Examples.outerCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.outerCtx

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_force_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_force_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_discard_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_discard_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_move_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_move_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_return_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_return_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.recapture' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.recapture

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_recapture_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_recapture_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_rewrap_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_rewrap_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.nestedFaultCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nestedFaultCtx

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_fault_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_fault_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.branchCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.branchCtx

/-- info: 'Minerva.Affect.OnceEta.Examples.nested_branch_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.nested_branch_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapCtx

/-- info: 'Minerva.Affect.OnceEta.Examples.closeTail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.closeTail

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper_close_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper_close_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.genWrapCtx' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.genWrapCtx

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper_gen_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper_gen_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.labelTail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.labelTail

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper_label_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper_label_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.strandTail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.strandTail

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper_strandsAll_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper_strandsAll_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.wrapper_spent_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.wrapper_spent_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.usedMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.usedMake

/-- info: 'Minerva.Affect.OnceEta.Examples.fabTail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.fabTail

/-- info: 'Minerva.Affect.OnceEta.Examples.used_make_label_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.used_make_label_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.used_make_fabrication_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.used_make_fabrication_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.ground' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.ground

/-- info: 'Minerva.Affect.OnceEta.Examples.innerMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.innerMake

/-- info: 'Minerva.Affect.OnceEta.Examples.plainMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.plainMake

/-- info: 'Minerva.Affect.OnceEta.Examples.laterMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.laterMake

/-- info: 'Minerva.Affect.OnceEta.Examples.allocation_count_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.allocation_count_separates

/-- info: 'Minerva.Affect.OnceEta.Examples.allocation_count_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.allocation_count_agrees

/-- info: 'Minerva.Affect.OnceEta.Examples.litValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.litValue

/-- info: 'Minerva.Affect.OnceEta.Examples.refuseValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.refuseValue

/-- info: 'Minerva.Affect.OnceEta.Examples.refuseAfterMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.refuseAfterMake

/-- info: 'Minerva.Affect.OnceEta.Examples.absorbing_hides_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.absorbing_hides_count

/-- info: 'Minerva.Affect.OnceEta.Examples.closeValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.closeValue

/-- info: 'Minerva.Affect.OnceEta.Examples.open_set_dead_under_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.open_set_dead_under_returns

/-- info: 'Minerva.Affect.OnceEta.Examples.ownerValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.ownerValue

/-- info: 'Minerva.Affect.OnceEta.Examples.owner_label_observed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.owner_label_observed

/-- info: 'Minerva.Affect.OnceEta.Examples.label_base_matters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Examples.label_base_matters

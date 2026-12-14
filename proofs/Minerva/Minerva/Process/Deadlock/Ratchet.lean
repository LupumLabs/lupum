import Minerva.Process.Deadlock.Control
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.DeriveFintype

/-!
# A three-lock ratchet: stuck reachability counts

## The question

Fix a set of locks. Call two balanced scripts equivalent when every balanced context
gives the same answer to "is a stuck state reachable". Is the number of classes
finite (register Q393)? A finite number with an effective representative would bound
each thread by a function of the lock count.

## What the module owns

* `follower k` and `pacer j`: two scripts over the three locks `a`, `b`, `c`.
  The pacer takes `c`, takes `a`, returns `c`, then `j` times hands over from `a` to
  `b` and back (`+b -a +a -b`), then returns `a`. The follower takes `c` and keeps it
  to the end; it runs `k` units `+a -a +b -b`, then the block `+a +b -b -a`.
* The gate: `c` orders the two starts. A follower that starts first runs alone. A
  pacer that starts first holds `a` when it returns `c`.
* The ratchet: the follower takes `a` only while the pacer holds `b` alone, and takes
  `b` only while the pacer holds `a` alone. So each unit of the follower uses one
  handover of the pacer, and no handover serves two units.
* `stuck_iff`: a stuck state of `follower k` beside `pacer j` is reachable exactly
  when k < j. Forward: `stuck_of_lt` runs the two scripts in step and stops with the
  follower at `a` wanting `b` and the pacer at `b` wanting `a`. Reverse:
  `not_stuck_of_le` keeps the invariant `Inv`, which bounds the handovers left to the
  pacer by the units left to the follower.
* `separated`: for k < k' the context `pacer k'` is stuck beside `follower k` and
  deadlock free beside `follower k'`. `follower_injective`: scripts `follower k` with
  equal answers in every one-thread `WF`, `Balanced`, `NoReacquire` context have equal
  k. `no_finite_summary`: no map from scripts to a finite type determines the answer
  in every context. Three locks suffice (`card_lock`).
* Shape: `pair_wf`, `pair_balanced`, `pair_noReacquire` for every k and j.

## Non-claims

Three locks suffice for infinitely many contextual classes (Q393), so the proposed
finite representative route fails. The Lean theorem uses this three-lock alphabet;
it does not separately state transport to every larger alphabet. This result alone
does not decide fixed-parameter tractability in the lock count (Q366).
Two locks: a reported exhaustive check over all balanced
words of length at most 10 finds four classes against one-thread contexts and the
same four against two-thread contexts of length at most 6; that is a finite check
recorded in the register, not a theorem here. The context here has one thread;
contexts with more threads are not needed for the separation and are not treated.
The follower and the pacer re-acquire released locks without bound. These are model
theorems over the script semantics of `Locks`. They make no claim about a Rust
source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Ratchet

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Control

/-- Three locks: the two ratchet locks and the gate. -/
inductive Lock
  | a
  | b
  | c
  deriving DecidableEq, Fintype

/-- The script under test and its one-thread context. -/
inductive Side
  | follower
  | pacer
  deriving DecidableEq, Fintype

/-- Two scripts side by side. -/
def pair (w c : List (Op Lock)) : Side → List (Op Lock)
  | .follower => w
  | .pacer => c

/-- A stuck state is reachable from the root. -/
def StuckReachable (P : Side → List (Op Lock)) : Prop :=
  ∃ s, system.Reach (root P) s ∧ Stuck system Final s

/-! ## The scripts -/

/-- One unit of the follower: touch `a`, then touch `b`. -/
def unit : List (Op Lock) :=
  [.acquire .a, .release .a, .acquire .b, .release .b]

/-- The closing block of the follower: `b` inside `a`. -/
def trap : List (Op Lock) :=
  [.acquire .a, .acquire .b, .release .b, .release .a]

/-- The follower: hold the gate, run `k` units, then the closing block. -/
def follower (k : ℕ) : List (Op Lock) :=
  .acquire .c :: (List.replicate k unit).flatten ++ trap ++ [.release .c]

/-- One handover of the pacer from `a` to `b` and back. -/
def handover : List (Op Lock) :=
  [.acquire .b, .release .a, .acquire .a, .release .b]

/-- The pacer: take `a` under the gate, run `j` handovers, return `a`. -/
def pacer (j : ℕ) : List (Op Lock) :=
  [.acquire .c, .acquire .a, .release .c] ++ (List.replicate j handover).flatten ++
    [.release .a]

theorem card_lock : Fintype.card Lock = 3 :=
  rfl

/-! ## Control states -/

/-- Control states of the follower. The index counts the units after the current one. -/
inductive FC
  | init (n : ℕ)
  | loop (n : ℕ)
  | hasA (n : ℕ)
  | wantB (n : ℕ)
  | hasB (n : ℕ)
  | trapA
  | trapAB
  | trapA'
  | last
  | done

/-- Control states of the pacer. The index counts the handovers after the current one. -/
inductive PC
  | init (n : ℕ)
  | hasC (n : ℕ)
  | hasCA (n : ℕ)
  | loop (n : ℕ)
  | hasAB (n : ℕ)
  | hasB (n : ℕ)
  | hasBA (n : ℕ)
  | done

/-- The control states of each thread. -/
abbrev Ctl : Side → Type
  | .follower => FC
  | .pacer => PC

def nextF : FC → Option (Op Lock × FC)
  | .init n => some (.acquire .c, .loop n)
  | .loop 0 => some (.acquire .a, .trapA)
  | .loop (n + 1) => some (.acquire .a, .hasA n)
  | .hasA n => some (.release .a, .wantB n)
  | .wantB n => some (.acquire .b, .hasB n)
  | .hasB n => some (.release .b, .loop n)
  | .trapA => some (.acquire .b, .trapAB)
  | .trapAB => some (.release .b, .trapA')
  | .trapA' => some (.release .a, .last)
  | .last => some (.release .c, .done)
  | .done => none

def nextP : PC → Option (Op Lock × PC)
  | .init n => some (.acquire .c, .hasC n)
  | .hasC n => some (.acquire .a, .hasCA n)
  | .hasCA n => some (.release .c, .loop n)
  | .loop 0 => some (.release .a, .done)
  | .loop (n + 1) => some (.acquire .b, .hasAB n)
  | .hasAB n => some (.release .a, .hasB n)
  | .hasB n => some (.acquire .a, .hasBA n)
  | .hasBA n => some (.release .b, .loop n)
  | .done => none

/-- The follower from a unit boundary with `n` units left. -/
def bodyF : ℕ → List (Op Lock)
  | 0 => trap ++ [.release .c]
  | n + 1 => unit ++ bodyF n

/-- The pacer from a handover boundary with `n` handovers left. -/
def bodyP : ℕ → List (Op Lock)
  | 0 => [.release .a]
  | n + 1 => handover ++ bodyP n

def progF : FC → List (Op Lock)
  | .init n => .acquire .c :: bodyF n
  | .loop n => bodyF n
  | .hasA n => .release .a :: .acquire .b :: .release .b :: bodyF n
  | .wantB n => .acquire .b :: .release .b :: bodyF n
  | .hasB n => .release .b :: bodyF n
  | .trapA => [.acquire .b, .release .b, .release .a, .release .c]
  | .trapAB => [.release .b, .release .a, .release .c]
  | .trapA' => [.release .a, .release .c]
  | .last => [.release .c]
  | .done => []

def progP : PC → List (Op Lock)
  | .init n => .acquire .c :: .acquire .a :: .release .c :: bodyP n
  | .hasC n => .acquire .a :: .release .c :: bodyP n
  | .hasCA n => .release .c :: bodyP n
  | .loop n => bodyP n
  | .hasAB n => .release .a :: .acquire .a :: .release .b :: bodyP n
  | .hasB n => .acquire .a :: .release .b :: bodyP n
  | .hasBA n => .release .b :: bodyP n
  | .done => []

def holdF : FC → Finset Lock
  | .init _ => ∅
  | .loop _ => {.c}
  | .hasA _ => {.a, .c}
  | .wantB _ => {.c}
  | .hasB _ => {.b, .c}
  | .trapA => {.a, .c}
  | .trapAB => {.b, .a, .c}
  | .trapA' => {.a, .c}
  | .last => {.c}
  | .done => ∅

def holdP : PC → Finset Lock
  | .init _ => ∅
  | .hasC _ => {.c}
  | .hasCA _ => {.a, .c}
  | .loop _ => {.a}
  | .hasAB _ => {.b, .a}
  | .hasB _ => {.b}
  | .hasBA _ => {.a, .b}
  | .done => ∅

/-- The two scripts as control automata. -/
def pres : Presentation Lock Side Ctl where
  next
    | .follower => nextF
    | .pacer => nextP
  prog
    | .follower => progF
    | .pacer => progP
  hold
    | .follower => holdF
    | .pacer => holdP
  prog_none := by
    rintro (_ | _) c h <;> cases c <;> first | rfl | (rename_i n; cases n <;> cases h) | cases h
  prog_some := by
    rintro (_ | _) c op d h <;> cases c <;> (try rename_i n; cases n) <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> rfl
  hold_none := by
    rintro (_ | _) c h <;> cases c <;> first | rfl | (rename_i n; cases n <;> cases h) | cases h
  hold_some := by
    rintro (_ | _) c op d h <;> cases c <;> (try rename_i n; cases n) <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp only [holdF, holdP, record] <;> decide
  release_mem := by
    rintro (_ | _) c l d h <;> cases c <;> (try rename_i n; cases n) <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, Op.release.injEq,
        reduceCtorEq, false_and] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp only [holdF, holdP] <;> decide

/-- A configuration from its two control states. -/
def mk (f : FC) (p : PC) : ∀ i, Ctl i
  | .follower => f
  | .pacer => p

theorem update_follower (f f' : FC) (p : PC) :
    Function.update (mk f p) .follower f' = mk f' p := by
  funext i
  cases i <;> simp [mk]

theorem update_pacer (f : FC) (p p' : PC) :
    Function.update (mk f p) .pacer p' = mk f p' := by
  funext i
  cases i <;> simp [mk]

theorem eq_mk (c : ∀ i, Ctl i) : c = mk (c .follower) (c .pacer) := by
  funext i
  cases i <;> rfl

theorem bodyF_eq (n : ℕ) :
    bodyF n = (List.replicate n unit).flatten ++ trap ++ [.release .c] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bodyF, ih, List.replicate_succ]

theorem bodyP_eq (n : ℕ) : bodyP n = (List.replicate n handover).flatten ++ [.release .a] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bodyP, ih, List.replicate_succ]

/-- The control automata present the scripts. -/
theorem prog_init (k j : ℕ) (i : Side) :
    pres.prog i (mk (.init k) (.init j) i) = pair (follower k) (pacer j) i := by
  cases i
  · simp [pres, mk, progF, pair, follower, bodyF_eq]
  · simp [pres, mk, progP, pair, pacer, bodyP_eq]

theorem hold_init (k j : ℕ) (i : Side) : pres.hold i (mk (.init k) (.init j) i) = ∅ := by
  cases i <;> rfl

theorem rep_init (k j : ℕ) :
    pres.Rep (mk (.init k) (.init j)) (root (pair (follower k) (pacer j))) :=
  Presentation.rep_root (prog_init k j) (hold_init k j)

/-- The pair releases only held locks. -/
theorem pair_wf (k j : ℕ) : WF (pair (follower k) (pacer j)) :=
  Presentation.wf_of (prog_init k j) (hold_init k j)

/-- The pair ends with no lock held. -/
theorem pair_balanced (k j : ℕ) : Balanced (pair (follower k) (pacer j)) :=
  Presentation.balanced_of (prog_init k j) (hold_init k j)

/-- Neither script acquires a lock that it holds. -/
theorem pair_noReacquire (k j : ℕ) : Reduction.NoReacquire (pair (follower k) (pacer j)) := by
  refine Presentation.noReacquire_of (prog_init k j) (hold_init k j) ?_
  rintro (_ | _) c l d h <;> cases c <;> (try rename_i n; cases n) <;>
    simp only [pres, nextF, nextP, Option.some.injEq, Prod.mk.injEq, Op.acquire.injEq,
      reduceCtorEq, false_and] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [pres, holdF, holdP] <;> decide

/-! ## Steps of the pair -/

/-- A step of the follower beside a fixed pacer. -/
theorem step_follower {f f' : FC} {p : PC} {op : Op Lock} (hn : nextF f = some (op, f'))
    (hfree : ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) :
    pres.lts.step (mk f p) .follower (mk f' p) :=
  ⟨op, f', hn, (update_follower f f' p).symm, fun l hl j => by
    cases j
    · exact (hfree l hl).1
    · exact (hfree l hl).2⟩

/-- A step of the pacer beside a fixed follower. -/
theorem step_pacer {f : FC} {p p' : PC} {op : Op Lock} (hn : nextP p = some (op, p'))
    (hfree : ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) :
    pres.lts.step (mk f p) .pacer (mk f p') :=
  ⟨op, p', hn, (update_pacer f p p').symm, fun l hl j => by
    cases j
    · exact (hfree l hl).1
    · exact (hfree l hl).2⟩

/-- Every step of the pair is a step of the follower or of the pacer. -/
theorem step_cases {f : FC} {p : PC} {i : Side} {c' : ∀ i, Ctl i}
    (h : pres.lts.step (mk f p) i c') :
    (∃ op f', nextF f = some (op, f') ∧ c' = mk f' p ∧
      ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) ∨
    (∃ op p', nextP p = some (op, p') ∧ c' = mk f p' ∧
      ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) := by
  obtain ⟨op, d, hn, rfl, hen⟩ := h
  cases i
  · exact Or.inl ⟨op, d, hn, update_follower f d p, fun l hl =>
      ⟨hen l hl .follower, hen l hl .pacer⟩⟩
  · exact Or.inr ⟨op, d, hn, update_pacer f p d, fun l hl =>
      ⟨hen l hl .follower, hen l hl .pacer⟩⟩

/-! ## Forward: the follower meets a handover at its closing block -/

/-- One unit of the follower beside one handover of the pacer. -/
theorem reach_unit (n m : ℕ) :
    pres.lts.Reach (mk (.loop (n + 1)) (.loop (m + 1))) (mk (.loop n) (.loop m)) := by
  have h1 : pres.lts.step (mk (.loop (n + 1)) (.loop (m + 1))) .pacer
      (mk (.loop (n + 1)) (.hasAB m)) :=
    step_pacer rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h2 : pres.lts.step (mk (.loop (n + 1)) (.hasAB m)) .pacer (mk (.loop (n + 1)) (.hasB m)) :=
    step_pacer rfl (by rintro l ⟨⟩)
  have h3 : pres.lts.step (mk (.loop (n + 1)) (.hasB m)) .follower (mk (.hasA n) (.hasB m)) :=
    step_follower rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h4 : pres.lts.step (mk (.hasA n) (.hasB m)) .follower (mk (.wantB n) (.hasB m)) :=
    step_follower rfl (by rintro l ⟨⟩)
  have h5 : pres.lts.step (mk (.wantB n) (.hasB m)) .pacer (mk (.wantB n) (.hasBA m)) :=
    step_pacer rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h6 : pres.lts.step (mk (.wantB n) (.hasBA m)) .pacer (mk (.wantB n) (.loop m)) :=
    step_pacer rfl (by rintro l ⟨⟩)
  have h7 : pres.lts.step (mk (.wantB n) (.loop m)) .follower (mk (.hasB n) (.loop m)) :=
    step_follower rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h8 : pres.lts.step (mk (.hasB n) (.loop m)) .follower (mk (.loop n) (.loop m)) :=
    step_follower rfl (by rintro l ⟨⟩)
  exact .head h1 (.head h2 (.head h3 (.head h4 (.head h5 (.head h6 (.head h7 (.single h8)))))))

/-- `n` units of the follower beside `n` handovers of the pacer. -/
theorem reach_units (m : ℕ) :
    ∀ n, pres.lts.Reach (mk (.loop n) (.loop (n + m))) (mk (.loop 0) (.loop m))
  | 0 => by
    rw [Nat.zero_add]
    exact .refl _ _
  | n + 1 => by
    rw [Nat.add_right_comm]
    exact (reach_unit n (n + m)).trans (reach_units m n)

/-- Both scripts pass the gate, pacer first. -/
theorem reach_start (k j : ℕ) :
    pres.lts.Reach (mk (.init k) (.init j)) (mk (.loop k) (.loop j)) := by
  have h1 : pres.lts.step (mk (.init k) (.init j)) .pacer (mk (.init k) (.hasC j)) :=
    step_pacer rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h2 : pres.lts.step (mk (.init k) (.hasC j)) .pacer (mk (.init k) (.hasCA j)) :=
    step_pacer rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h3 : pres.lts.step (mk (.init k) (.hasCA j)) .pacer (mk (.init k) (.loop j)) :=
    step_pacer rfl (by rintro l ⟨⟩)
  have h4 : pres.lts.step (mk (.init k) (.loop j)) .follower (mk (.loop k) (.loop j)) :=
    step_follower rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  exact .head h1 (.head h2 (.head h3 (.single h4)))

/-- The closing block meets the next handover: each thread holds what the other wants. -/
theorem reach_trap (m : ℕ) :
    pres.lts.Reach (mk (.loop 0) (.loop (m + 1))) (mk .trapA (.hasB m)) := by
  have h1 : pres.lts.step (mk (.loop 0) (.loop (m + 1))) .pacer (mk (.loop 0) (.hasAB m)) :=
    step_pacer rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  have h2 : pres.lts.step (mk (.loop 0) (.hasAB m)) .pacer (mk (.loop 0) (.hasB m)) :=
    step_pacer rfl (by rintro l ⟨⟩)
  have h3 : pres.lts.step (mk (.loop 0) (.hasB m)) .follower (mk .trapA (.hasB m)) :=
    step_follower rfl (by rintro l ⟨⟩; simp [holdF, holdP])
  exact .head h1 (.head h2 (.single h3))

/-- The follower at `a` wanting `b` beside the pacer at `b` wanting `a` cannot move. -/
theorem terminal_trap (m : ℕ) : pres.lts.Terminal (mk .trapA (.hasB m)) := by
  intro i c' h
  rcases step_cases h with ⟨op, f', hn, -, hen⟩ | ⟨op, p', hn, -, hen⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn)
    exact absurd (hen _ rfl).2 (by simp [holdP])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hn)
    exact absurd (hen _ rfl).1 (by simp [holdF])

/-- More handovers than units: a stuck state is reachable. -/
theorem stuck_of_lt {k j : ℕ} (h : k < j) : StuckReachable (pair (follower k) (pacer j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = k + (m + 1) := ⟨j - k - 1, by omega⟩
  refine (Presentation.stuck_reachable_iff (rep_init k _)).mpr
    ⟨mk .trapA (.hasB m), ?_, terminal_trap m, .follower, by simp [pres, mk, nextF]⟩
  exact (reach_start k _).trans ((reach_units (m + 1) k).trans (reach_trap m))

/-! ## Reverse: the handovers left never exceed the units left -/

/-- The handovers of the pacer that a follower at a unit boundary can still use. -/
def avail : PC → ℕ
  | .init n => n
  | .hasC n => n
  | .hasCA n => n
  | .loop n => n
  | .hasAB n => n + 1
  | .hasB n => n + 1
  | .hasBA n => n
  | .done => 0

/-- The handovers of the pacer after the current one. -/
def units : PC → ℕ
  | .init n => n
  | .hasC n => n
  | .hasCA n => n
  | .loop n => n
  | .hasAB n => n
  | .hasB n => n
  | .hasBA n => n
  | .done => 0

/-- The pacer has taken the gate. -/
def Started : PC → Prop
  | .init _ => False
  | _ => True

/-- The bound that the ratchet keeps. -/
def Bound : FC → PC → Prop
  | .init n, p => avail p ≤ n
  | .loop n, p => Started p → avail p ≤ n
  | .hasA n, p => Started p → units p ≤ n
  | .wantB n, p => Started p → units p ≤ n
  | .hasB n, p => Started p → units p ≤ n
  | .trapA, p => Started p → p = .done
  | .trapAB, p => Started p → p = .done
  | .trapA', p => Started p → p = .done
  | .last, p => Started p → p = .done
  | .done, _ => True

/-- The invariant: no lock has two holders, and the bound holds. -/
def Inv (f : FC) (p : PC) : Prop :=
  Disjoint (holdF f) (holdP p) ∧ Bound f p

theorem Inv.step_follower {f f' : FC} {p : PC} {op : Op Lock} (h : Inv f p)
    (hn : nextF f = some (op, f')) (hen : ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) :
    Inv f' p := by
  obtain ⟨hd, hb⟩ := h
  cases f
  case done => simp [nextF] at hn
  case loop n =>
    cases n <;> simp only [nextF, Option.some.injEq, Prod.mk.injEq] at hn <;>
      obtain ⟨rfl, rfl⟩ := hn <;> cases p <;>
      simp_all [Inv, Bound, Started, avail, units, holdF, holdP]
  all_goals
    simp only [nextF, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    cases p <;> simp_all [Inv, Bound, Started, avail, units, holdF, holdP]

theorem Inv.step_pacer {f : FC} {p p' : PC} {op : Op Lock} (h : Inv f p)
    (hn : nextP p = some (op, p')) (hen : ∀ l, op = .acquire l → l ∉ holdF f ∧ l ∉ holdP p) :
    Inv f p' := by
  obtain ⟨hd, hb⟩ := h
  cases p
  case done => simp [nextP] at hn
  case loop n =>
    cases n <;> simp only [nextP, Option.some.injEq, Prod.mk.injEq] at hn <;>
      obtain ⟨rfl, rfl⟩ := hn <;> cases f <;>
      simp_all [Inv, Bound, Started, avail, units, holdF, holdP]
    omega
  all_goals
    simp only [nextP, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    cases f <;> simp_all [Inv, Bound, Started, avail, units, holdF, holdP] <;> omega

/-- The invariant holds along every run from a root with at most as many handovers as
units. -/
theorem inv_reach {k j : ℕ} (h : j ≤ k) {c : ∀ i, Ctl i}
    (hc : pres.lts.Reach (mk (.init k) (.init j)) c) : Inv (c .follower) (c .pacer) := by
  induction hc with
  | refl => exact ⟨by simp [mk, holdF], h⟩
  | @tail c c' _ hstep ih =>
    obtain ⟨i, hstep⟩ := hstep
    rw [eq_mk c] at hstep
    rcases step_cases hstep with ⟨op, f', hn, rfl, hen⟩ | ⟨op, p', hn, rfl, hen⟩
    · exact ih.step_follower hn hen
    · exact ih.step_pacer hn hen

/-- The follower is finished or waits for a lock that the pacer holds. -/
def WaitF : FC → PC → Prop
  | .init _, p => Lock.c ∈ holdP p
  | .loop _, p => Lock.a ∈ holdP p
  | .wantB _, p => Lock.b ∈ holdP p
  | .trapA, p => Lock.b ∈ holdP p
  | .done, _ => True
  | _, _ => False

/-- The pacer is finished or waits for a lock that the follower holds. -/
def WaitP : PC → FC → Prop
  | .init _, f => Lock.c ∈ holdF f
  | .hasC _, f => Lock.a ∈ holdF f
  | .loop (_ + 1), f => Lock.b ∈ holdF f
  | .hasB _, f => Lock.a ∈ holdF f
  | .done, _ => True
  | _, _ => False

theorem waitF_of {f : FC} {p : PC} (hd : Disjoint (holdF f) (holdP p))
    (h : ∀ op f', nextF f = some (op, f') →
      ∃ l, op = .acquire l ∧ (l ∈ holdF f ∨ l ∈ holdP p)) : WaitF f p := by
  cases f
  case loop n => cases n <;> simpa [WaitF, holdF] using h _ _ rfl
  all_goals first | trivial | simpa [WaitF, holdF] using h _ _ rfl

theorem waitP_of {f : FC} {p : PC} (hd : Disjoint (holdF f) (holdP p))
    (h : ∀ op p', nextP p = some (op, p') →
      ∃ l, op = .acquire l ∧ (l ∈ holdF f ∨ l ∈ holdP p)) : WaitP p f := by
  cases p
  case loop n => cases n <;> simpa [WaitP, holdP] using h _ _ rfl
  all_goals first | trivial | simpa [WaitP, holdP] using h _ _ rfl

/-- Under the invariant a pair of waiting threads has finished. -/
theorem done_of_wait {f : FC} {p : PC} (h : Inv f p) (hF : WaitF f p) (hP : WaitP p f) :
    f = .done ∧ p = .done := by
  obtain ⟨hd, hb⟩ := h
  cases p
  case loop n => cases n <;> cases f <;> simp_all [holdF, holdP, WaitF, WaitP]
  all_goals cases f <;> simp_all [Bound, Started, holdF, holdP, WaitF, WaitP]

/-- At most as many handovers as units: no stuck state is reachable. -/
theorem not_stuck_of_le {k j : ℕ} (h : j ≤ k) :
    ¬StuckReachable (pair (follower k) (pacer j)) := by
  intro hstuck
  obtain ⟨c, hreach, hterm, i, hi⟩ :=
    (Presentation.stuck_reachable_iff (rep_init k j)).mp hstuck
  have hinv := inv_reach h hreach
  rw [eq_mk c] at hterm
  have blocked : ∀ {op : Op Lock}, (¬∀ l, op = .acquire l →
      l ∉ holdF (c .follower) ∧ l ∉ holdP (c .pacer)) →
      ∃ l, op = .acquire l ∧ (l ∈ holdF (c .follower) ∨ l ∈ holdP (c .pacer)) := by
    intro op hne
    by_contra hcon
    exact hne fun l hl => ⟨fun hm => hcon ⟨l, hl, Or.inl hm⟩, fun hm => hcon ⟨l, hl, Or.inr hm⟩⟩
  obtain ⟨hf, hp⟩ := done_of_wait hinv
    (waitF_of hinv.1 fun op f' hn => blocked fun hen => hterm .follower _ (step_follower hn hen))
    (waitP_of hinv.1 fun op p' hn => blocked fun hen => hterm .pacer _ (step_pacer hn hen))
  cases i
  · exact hi (by rw [show c .follower = FC.done from hf]; rfl)
  · exact hi (by rw [show c .pacer = PC.done from hp]; rfl)

/-! ## The count and its consequences -/

/-- A stuck state of the follower with `k` units beside the pacer with `j` handovers is
reachable exactly when k < j. -/
theorem stuck_iff (k j : ℕ) : StuckReachable (pair (follower k) (pacer j)) ↔ k < j :=
  ⟨fun h => by_contra fun hlt => not_stuck_of_le (Nat.le_of_not_lt hlt) h, stuck_of_lt⟩

/-- Deadlock freedom of the pair is the converse order. -/
theorem deadlockFree_iff (k j : ℕ) :
    DeadlockFree system Final (root (pair (follower k) (pacer j))) ↔ j ≤ k := by
  rw [← Nat.not_lt, ← stuck_iff]
  constructor
  · rintro hfree ⟨s, hreach, hterm, hfin⟩
    exact hfin (hfree hreach hterm)
  · intro hno s hreach hterm
    by_contra hfin
    exact hno ⟨s, hreach, hterm, hfin⟩

/-- Two followers with different unit counts are separated by one pacer. -/
theorem separated {k k' : ℕ} (h : k < k') :
    StuckReachable (pair (follower k) (pacer k')) ∧
      ¬StuckReachable (pair (follower k') (pacer k')) :=
  ⟨(stuck_iff k k').mpr h, fun hs => Nat.lt_irrefl _ ((stuck_iff k' k').mp hs)⟩

/-- A one-thread context that is admissible beside every follower. -/
def Admissible (c : List (Op Lock)) : Prop :=
  ∀ k, WF (pair (follower k) c) ∧ Balanced (pair (follower k) c) ∧
    Reduction.NoReacquire (pair (follower k) c)

theorem pacer_admissible (j : ℕ) : Admissible (pacer j) :=
  fun k => ⟨pair_wf k j, pair_balanced k j, pair_noReacquire k j⟩

/-- Followers that agree in every admissible one-thread context have the same unit
count. So the contextual classes over three locks are infinite. -/
theorem follower_injective {k k' : ℕ}
    (h : ∀ c, Admissible c →
      (StuckReachable (pair (follower k) c) ↔ StuckReachable (pair (follower k') c))) :
    k = k' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd ((h _ (pacer_admissible k')).mp (separated hlt).1) (separated hlt).2
  · exact heq
  · exact absurd ((h _ (pacer_admissible k)).mpr (separated hgt).1) (separated hgt).2

/-- No finite summary of a script determines stuck reachability in every context: two
scripts with one summary are separated by an admissible one-thread context. -/
theorem no_finite_summary {S : Type*} [Finite S] (f : List (Op Lock) → S) :
    ∃ w w' c, f w = f w' ∧ Admissible c ∧
      StuckReachable (pair w c) ∧ ¬StuckReachable (pair w' c) := by
  obtain ⟨k, k', hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n => f (follower n)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, _, _, heq, pacer_admissible k', (separated hlt).1, (separated hlt).2⟩
  · exact ⟨_, _, _, heq.symm, pacer_admissible k, (separated hgt).1, (separated hgt).2⟩

end Minerva.Process.Deadlock.Ratchet

/-- info: 'Minerva.Process.Deadlock.Ratchet.card_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.card_lock

/-- info: 'Minerva.Process.Deadlock.Ratchet.update_follower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.update_follower

/-- info: 'Minerva.Process.Deadlock.Ratchet.update_pacer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.update_pacer

/-- info: 'Minerva.Process.Deadlock.Ratchet.eq_mk' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.eq_mk

/-- info: 'Minerva.Process.Deadlock.Ratchet.bodyF_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.bodyF_eq

/-- info: 'Minerva.Process.Deadlock.Ratchet.bodyP_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.bodyP_eq

/-- info: 'Minerva.Process.Deadlock.Ratchet.prog_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.prog_init

/-- info: 'Minerva.Process.Deadlock.Ratchet.hold_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.hold_init

/-- info: 'Minerva.Process.Deadlock.Ratchet.rep_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.rep_init

/-- info: 'Minerva.Process.Deadlock.Ratchet.pair_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.pair_wf

/-- info: 'Minerva.Process.Deadlock.Ratchet.pair_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.pair_balanced

/-- info: 'Minerva.Process.Deadlock.Ratchet.pair_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.pair_noReacquire

/-- info: 'Minerva.Process.Deadlock.Ratchet.step_follower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.step_follower

/-- info: 'Minerva.Process.Deadlock.Ratchet.step_pacer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.step_pacer

/-- info: 'Minerva.Process.Deadlock.Ratchet.step_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.step_cases

/-- info: 'Minerva.Process.Deadlock.Ratchet.reach_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.reach_unit

/-- info: 'Minerva.Process.Deadlock.Ratchet.reach_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.reach_units

/-- info: 'Minerva.Process.Deadlock.Ratchet.reach_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.reach_start

/-- info: 'Minerva.Process.Deadlock.Ratchet.reach_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.reach_trap

/-- info: 'Minerva.Process.Deadlock.Ratchet.terminal_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.terminal_trap

/-- info: 'Minerva.Process.Deadlock.Ratchet.stuck_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.stuck_of_lt

/-- info: 'Minerva.Process.Deadlock.Ratchet.Inv.step_follower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.Inv.step_follower

/-- info: 'Minerva.Process.Deadlock.Ratchet.Inv.step_pacer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.Inv.step_pacer

/-- info: 'Minerva.Process.Deadlock.Ratchet.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.inv_reach

/-- info: 'Minerva.Process.Deadlock.Ratchet.waitF_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.waitF_of

/-- info: 'Minerva.Process.Deadlock.Ratchet.waitP_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.waitP_of

/-- info: 'Minerva.Process.Deadlock.Ratchet.done_of_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.done_of_wait

/-- info: 'Minerva.Process.Deadlock.Ratchet.not_stuck_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.not_stuck_of_le

/-- info: 'Minerva.Process.Deadlock.Ratchet.stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.stuck_iff

/-- info: 'Minerva.Process.Deadlock.Ratchet.deadlockFree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.deadlockFree_iff

/-- info: 'Minerva.Process.Deadlock.Ratchet.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.separated

/-- info: 'Minerva.Process.Deadlock.Ratchet.pacer_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.pacer_admissible

/-- info: 'Minerva.Process.Deadlock.Ratchet.follower_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.follower_injective

/-- info: 'Minerva.Process.Deadlock.Ratchet.no_finite_summary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Ratchet.no_finite_summary

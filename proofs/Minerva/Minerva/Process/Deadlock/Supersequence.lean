import Minerva.Process.Deadlock.Control
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Sublists
import Mathlib.GroupTheory.Perm.Fin

/-!
# Common supersequences as stuck states of lock scripts with few locks

## The question

Is stuck reachability of balanced straight-line lock scripts fixed-parameter
tractable in the number of locks, when a thread may release in any order and take a
released lock again (register Q366)? The problem is in XP by the cutoff to as many
threads as locks. This module gives a reduction from SHORTEST COMMON SUPERSEQUENCE
with a prescribed letter count, where the lock count depends only on the number of
strings and the alphabet size, and proves it correct.

## What the module owns

* `Lock k A`: a gate for each of the `k` strings, a ring lock for each thread, an
  offer lock for each letter and one turn lock (`card_lock`: 2k + 2|A| + 1).
* `scripts succ x L`: `k` followers and one pacer for each letter, over the threads
  `Fin k ⊕ A`. `succ` is the ring order of the threads.
  The follower of string `x i` takes its gate, then for each letter `a` of the string
  runs `+offer a, -offer a, +turn, -turn`, then the ring block, then returns the gate.
  The pacer of letter `a` takes every gate, takes `offer a`, returns the gates, then
  `L a` times runs the phase `+turn, -offer a, +offer a, -turn`, then the ring block,
  then returns `offer a`. The ring block of thread `t` is
  `+ring t, +ring (succ t), -ring (succ t), -ring t`.
* The mechanism. A pacer holds its offer lock except inside a phase, so a follower
  passes a letter only inside a phase of that letter. The turn lock orders the
  phases, and a follower must take the turn lock between two letters, so no phase
  serves one follower twice. A follower that starts before some pacer has closed its
  offer keeps that pacer behind its gate until the follower has finished. A wait
  cycle needs every thread at its ring block.
* `stuck_gives_supersequence`: a reachable stuck state gives a word `y` with
  `y.count a = L a` for every letter and every `x i` a subsequence of `y`. The word is
  the order in which the phases opened. The proof keeps the invariant `Inv`.
* `supersequence_gives_stuck`: such a word gives a reachable stuck state: the pacers
  start, the followers start, the phases open in the order of `y`, and each follower
  passes a letter whenever the open phase shows its next letter.
* `stuck_iff_supersequence`: the equivalence, for a finite alphabet with decidable
  equality, a nonempty thread set and a ring order without fixed points that reaches
  every thread from every thread.
* Shape: `scripts_wf`, `scripts_balanced`, `scripts_noReacquire`. Size:
  `follower_length` (4 |x i| + 6) and `pacer_length` (2k + 4 L a + 6).

## Non-claims

The equivalence is a model-level reduction from the problem "is there a common
supersequence with exactly `L a` occurrences of each letter `a`". The alphabet is
finite with decidable equality. The ring order is supplied with no fixed points
and with every thread reachable from every other; `exists_ring_scripts` packages
such an order when k + |A| is at least two. The library has no complexity classes
or runtime theorem. Hardness for XNLP is not treated. A many-one map from the length
form and the form with one literal script (Q392) are not in this module:
`SupersequenceLength` and `OneWord` own them. The scripts re-acquire released locks
without bound.

The following complexity corollary is a paper argument, outside Lean. Pietrzak's
Theorem 1 and Section 3.1 establish W[1]-hardness of binary SHORTEST COMMON
SUPERSEQUENCE parameterized by the number k of strings (JCSS 67(4), 2003,
doi:10.1016/S0022-0000(03)00078-3;
https://crypto.ethz.ch/publications/files/Pietrz03.pdf). For a length budget λ,
let S be the sum of the input lengths. If λ ≥ S, concatenation answers yes.
Otherwise λ < S, so the λ + 1 binary count vectors (a, λ - a) give polynomially
many queries of polynomial script size, even when λ is binary encoded. A common
supersequence of length at most λ exists exactly when one of these exact-count
queries succeeds: pad a shorter word to length λ, or read a length-λ witness.
Each query has m = 2k + 5 locks and n = k + 2 threads. Thus STUCK is hard for W[1]
under parameterized polynomial-time Turing reductions in m (Q366), and also in
m + q because the number q of distinct scripts is at most n, so m + q ≤ 3k + 7.
This argument is not a many-one hardness proof from the length problem, and it does
not settle hardness for a constant q (Q392). `SupersequenceLength.scs_iff_tern` gives
one instance for the length problem over three letters, and `OneWord` gives q = 1;
the hardness of the source problem stays a paper statement. `SupersequenceClique` gives
a reduction from PARTITIONED CLIQUE with 2r + 7 locks for r classes, so that no
published hardness theorem about supersequences is a premise. No novelty claim is made.

These are model theorems over the script semantics of `Locks`. They make no claim
about a Rust source program or the shipped explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Supersequence

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Control
open scoped List

/-- The locks: a gate for each string, a ring lock for each thread, an offer lock for
each letter and the turn lock. -/
inductive Lock (k : ℕ) (A : Type)
  | gate (i : Fin k)
  | ring (t : Fin k ⊕ A)
  | offer (a : A)
  | turn
  deriving DecidableEq

variable {k : ℕ} {A : Type}

/-! ## The scripts -/

section Scripts

variable (succ : Fin k ⊕ A → Fin k ⊕ A)

/-- The ring block of thread `t`: hold the own ring lock and touch the next one. -/
def ringBlock (t : Fin k ⊕ A) : List (Op (Lock k A)) :=
  [.acquire (.ring t), .acquire (.ring (succ t)), .release (.ring (succ t)), .release (.ring t)]

/-- A follower passes one letter: touch its offer lock, then touch the turn lock. -/
def letter (a : A) : List (Op (Lock k A)) :=
  [.acquire (.offer a), .release (.offer a), .acquire .turn, .release .turn]

/-- The follower of the string `w`. -/
def follower (i : Fin k) (w : List A) : List (Op (Lock k A)) :=
  .acquire (.gate i) :: w.flatMap letter ++ ringBlock succ (.inl i) ++ [.release (.gate i)]

/-- One phase of the pacer of `a`: under the turn lock, open the offer and close it. -/
def phase (a : A) : List (Op (Lock k A)) :=
  [.acquire .turn, .release (.offer a), .acquire (.offer a), .release .turn]

/-- The pacer of the letter `a` with `n` phases. -/
def pacer (a : A) (n : ℕ) : List (Op (Lock k A)) :=
  (List.finRange k).map (fun g => .acquire (.gate g)) ++ [.acquire (.offer a)] ++
    (List.finRange k).map (fun g => .release (.gate g)) ++ (List.replicate n (phase a)).flatten ++
    ringBlock succ (.inr a) ++ [.release (.offer a)]

/-- The scripts of the instance: a follower for each string, a pacer for each letter. -/
def scripts (x : Fin k → List A) (L : A → ℕ) : Fin k ⊕ A → List (Op (Lock k A))
  | .inl i => follower succ i (x i)
  | .inr a => pacer succ a (L a)

theorem follower_length (i : Fin k) (w : List A) :
    (follower succ i w).length = 4 * w.length + 6 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [follower, List.length_cons, List.length_append, List.flatMap_cons] at ih ⊢
    simp only [letter, ringBlock, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem pacer_length (a : A) (n : ℕ) : (pacer succ a n).length = 2 * k + 4 * n + 6 := by
  simp [pacer, phase, ringBlock]
  omega

end Scripts

/-! ## Control states -/

/-- Control states of a follower. `pre` is the part of the string already passed and
`todo` the part after the current letter. -/
inductive FC (A : Type)
  | idle (todo : List A)
  | want (pre : List A) (a : A) (todo : List A)
  | has (pre : List A) (a : A) (todo : List A)
  | sync (pre todo : List A)
  | synced (pre todo : List A)
  | r0 (pre : List A)
  | r1 (pre : List A)
  | r2 (pre : List A)
  | r3 (pre : List A)
  | last (pre : List A)
  | done (pre : List A)

/-- Control states of a pacer. `n` counts the phases after the current point. -/
inductive PC (k : ℕ)
  | enter (g : Fin k) (n : ℕ)
  | close (n : ℕ)
  | leave (g : Fin k) (n : ℕ)
  | turn (n : ℕ)
  | opening (n : ℕ)
  | offered (n : ℕ)
  | closing (n : ℕ)
  | r0
  | r1
  | r2
  | r3
  | last
  | done

/-- The control states of each thread. -/
abbrev Ctl (k : ℕ) (A : Type) : Fin k ⊕ A → Type
  | .inl _ => FC A
  | .inr _ => PC k

/-- A follower between two letters: at the next letter, or at the ring block. -/
def FC.go (pre : List A) : List A → FC A
  | [] => .r0 pre
  | a :: todo => .want pre a todo

/-- A pacer between two phases: at the next phase, or at the ring block. -/
def PC.loop : ℕ → PC k
  | 0 => .r0
  | n + 1 => .turn n

/-- A pacer about to take gate `j`, or the offer after the last gate. -/
def PC.enterFrom (j n : ℕ) : PC k :=
  if h : j < k then .enter ⟨j, h⟩ n else .close n

/-- A pacer about to return gate `j`, or between phases after the last gate. -/
def PC.leaveFrom (j n : ℕ) : PC k :=
  if h : j < k then .leave ⟨j, h⟩ n else .loop n

section Laws

variable [DecidableEq A]

/-- The gates below `j`. -/
def below (j : ℕ) : Finset (Lock k A) :=
  (Finset.univ.filter fun g : Fin k => g.val < j).image .gate

/-- The gates from `j` on. -/
def above (j : ℕ) : Finset (Lock k A) :=
  (Finset.univ.filter fun g : Fin k => j ≤ g.val).image .gate

@[simp] theorem gate_mem_below {g : Fin k} {j : ℕ} :
    (Lock.gate g : Lock k A) ∈ below j ↔ g.val < j := by
  simp [below]

@[simp] theorem ring_not_mem_below {t : Fin k ⊕ A} {j : ℕ} : Lock.ring t ∉ below (k := k) j := by
  simp [below]

@[simp] theorem offer_not_mem_below {a : A} {j : ℕ} : Lock.offer a ∉ below (k := k) j := by
  simp [below]

@[simp] theorem turn_not_mem_below {j : ℕ} : (Lock.turn : Lock k A) ∉ below j := by
  simp [below]

@[simp] theorem gate_mem_above {g : Fin k} {j : ℕ} :
    (Lock.gate g : Lock k A) ∈ above j ↔ j ≤ g.val := by
  simp [above]

@[simp] theorem ring_not_mem_above {t : Fin k ⊕ A} {j : ℕ} : Lock.ring t ∉ above (k := k) j := by
  simp [above]

@[simp] theorem offer_not_mem_above {a : A} {j : ℕ} : Lock.offer a ∉ above (k := k) j := by
  simp [above]

@[simp] theorem turn_not_mem_above {j : ℕ} : (Lock.turn : Lock k A) ∉ above j := by
  simp [above]

end Laws

section Control

variable [DecidableEq A] (succ : Fin k ⊕ A → Fin k ⊕ A)

def nextF (i : Fin k) : FC A → Option (Op (Lock k A) × FC A)
  | .idle todo => some (.acquire (.gate i), .go [] todo)
  | .want pre a todo => some (.acquire (.offer a), .has pre a todo)
  | .has pre a todo => some (.release (.offer a), .sync (pre ++ [a]) todo)
  | .sync pre todo => some (.acquire .turn, .synced pre todo)
  | .synced pre todo => some (.release .turn, .go pre todo)
  | .r0 pre => some (.acquire (.ring (.inl i)), .r1 pre)
  | .r1 pre => some (.acquire (.ring (succ (.inl i))), .r2 pre)
  | .r2 pre => some (.release (.ring (succ (.inl i))), .r3 pre)
  | .r3 pre => some (.release (.ring (.inl i)), .last pre)
  | .last pre => some (.release (.gate i), .done pre)
  | .done _ => none

def nextP (a : A) : PC k → Option (Op (Lock k A) × PC k)
  | .enter g n => some (.acquire (.gate g), .enterFrom (g.val + 1) n)
  | .close n => some (.acquire (.offer a), .leaveFrom 0 n)
  | .leave g n => some (.release (.gate g), .leaveFrom (g.val + 1) n)
  | .turn n => some (.acquire .turn, .opening n)
  | .opening n => some (.release (.offer a), .offered n)
  | .offered n => some (.acquire (.offer a), .closing n)
  | .closing n => some (.release .turn, .loop n)
  | .r0 => some (.acquire (.ring (.inr a)), .r1)
  | .r1 => some (.acquire (.ring (succ (.inr a))), .r2)
  | .r2 => some (.release (.ring (succ (.inr a))), .r3)
  | .r3 => some (.release (.ring (.inr a)), .last)
  | .last => some (.release (.offer a), .done)
  | .done => none

/-- A follower from a letter boundary. -/
def restF (i : Fin k) (todo : List A) : List (Op (Lock k A)) :=
  todo.flatMap letter ++ (ringBlock succ (.inl i) ++ [.release (.gate i)])

def progF (i : Fin k) : FC A → List (Op (Lock k A))
  | .idle todo => .acquire (.gate i) :: restF succ i todo
  | .want _ a todo =>
    .acquire (.offer a) :: .release (.offer a) :: .acquire .turn :: .release .turn ::
      restF succ i todo
  | .has _ a todo => .release (.offer a) :: .acquire .turn :: .release .turn :: restF succ i todo
  | .sync _ todo => .acquire .turn :: .release .turn :: restF succ i todo
  | .synced _ todo => .release .turn :: restF succ i todo
  | .r0 _ =>
    [.acquire (.ring (.inl i)), .acquire (.ring (succ (.inl i))),
      .release (.ring (succ (.inl i))), .release (.ring (.inl i)), .release (.gate i)]
  | .r1 _ =>
    [.acquire (.ring (succ (.inl i))), .release (.ring (succ (.inl i))),
      .release (.ring (.inl i)), .release (.gate i)]
  | .r2 _ => [.release (.ring (succ (.inl i))), .release (.ring (.inl i)), .release (.gate i)]
  | .r3 _ => [.release (.ring (.inl i)), .release (.gate i)]
  | .last _ => [.release (.gate i)]
  | .done _ => []

/-- A pacer from a phase boundary with `n` phases left. -/
def bodyP (a : A) : ℕ → List (Op (Lock k A))
  | 0 => ringBlock succ (.inr a) ++ [.release (.offer a)]
  | n + 1 => phase a ++ bodyP a n

/-- A pacer from the return of gate `j`. -/
def leaveOps (a : A) (j n : ℕ) : List (Op (Lock k A)) :=
  ((List.finRange k).drop j).map (fun g => .release (.gate g)) ++ bodyP succ a n

/-- A pacer from the acquire of gate `j`. -/
def enterOps (a : A) (j n : ℕ) : List (Op (Lock k A)) :=
  ((List.finRange k).drop j).map (fun g => .acquire (.gate g)) ++
    .acquire (.offer a) :: leaveOps succ a 0 n

def progP (a : A) : PC k → List (Op (Lock k A))
  | .enter g n => enterOps succ a g n
  | .close n => .acquire (.offer a) :: leaveOps succ a 0 n
  | .leave g n => leaveOps succ a g n
  | .turn n =>
    .acquire .turn :: .release (.offer a) :: .acquire (.offer a) :: .release .turn ::
      bodyP succ a n
  | .opening n => .release (.offer a) :: .acquire (.offer a) :: .release .turn :: bodyP succ a n
  | .offered n => .acquire (.offer a) :: .release .turn :: bodyP succ a n
  | .closing n => .release .turn :: bodyP succ a n
  | .r0 =>
    [.acquire (.ring (.inr a)), .acquire (.ring (succ (.inr a))),
      .release (.ring (succ (.inr a))), .release (.ring (.inr a)), .release (.offer a)]
  | .r1 =>
    [.acquire (.ring (succ (.inr a))), .release (.ring (succ (.inr a))),
      .release (.ring (.inr a)), .release (.offer a)]
  | .r2 => [.release (.ring (succ (.inr a))), .release (.ring (.inr a)), .release (.offer a)]
  | .r3 => [.release (.ring (.inr a)), .release (.offer a)]
  | .last => [.release (.offer a)]
  | .done => []

def holdF (i : Fin k) : FC A → Finset (Lock k A)
  | .idle _ => ∅
  | .want _ _ _ => {.gate i}
  | .has _ a _ => {.offer a, .gate i}
  | .sync _ _ => {.gate i}
  | .synced _ _ => {.turn, .gate i}
  | .r0 _ => {.gate i}
  | .r1 _ => {.ring (.inl i), .gate i}
  | .r2 _ => {.ring (succ (.inl i)), .ring (.inl i), .gate i}
  | .r3 _ => {.ring (.inl i), .gate i}
  | .last _ => {.gate i}
  | .done _ => ∅

def holdP (a : A) : PC k → Finset (Lock k A)
  | .enter g _ => below g
  | .close _ => below k
  | .leave g _ => insert (.offer a) (above g)
  | .turn _ => {.offer a}
  | .opening _ => {.turn, .offer a}
  | .offered _ => {.turn}
  | .closing _ => {.offer a, .turn}
  | .r0 => {.offer a}
  | .r1 => {.ring (.inr a), .offer a}
  | .r2 => {.ring (succ (.inr a)), .ring (.inr a), .offer a}
  | .r3 => {.ring (.inr a), .offer a}
  | .last => {.offer a}
  | .done => ∅

omit [DecidableEq A] in
theorem progF_go (i : Fin k) (pre todo : List A) :
    progF succ i (.go pre todo) = restF succ i todo := by
  cases todo <;> rfl

theorem holdF_go (i : Fin k) (pre todo : List A) : holdF succ i (.go pre todo) = {.gate i} := by
  cases todo <;> rfl

omit [DecidableEq A] in
theorem progP_loop (a : A) (n : ℕ) : progP succ a (.loop n) = bodyP succ a n := by
  cases n <;> rfl

theorem holdP_loop (a : A) (n : ℕ) : holdP succ a (.loop n : PC k) = {.offer a} := by
  cases n <;> rfl

omit [DecidableEq A] in
theorem drop_finRange (g : Fin k) :
    (List.finRange k).drop g = g :: (List.finRange k).drop (g + 1) := by
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

omit [DecidableEq A] in
theorem drop_finRange_of_le {j : ℕ} (h : k ≤ j) : (List.finRange k).drop j = [] :=
  List.drop_eq_nil_of_le (by simpa using h)

omit [DecidableEq A] in
theorem progP_enterFrom (a : A) (j n : ℕ) :
    progP succ a (.enterFrom j n) = enterOps succ a j n := by
  unfold PC.enterFrom
  split
  · rfl
  · rename_i h
    simp [progP, enterOps, drop_finRange_of_le (Nat.le_of_not_lt h)]

omit [DecidableEq A] in
theorem progP_leaveFrom (a : A) (j n : ℕ) :
    progP succ a (.leaveFrom j n) = leaveOps succ a j n := by
  unfold PC.leaveFrom
  split
  · rfl
  · rename_i h
    simp [progP_loop, leaveOps, drop_finRange_of_le (Nat.le_of_not_lt h)]

theorem holdP_enterFrom (a : A) (j n : ℕ) : holdP succ a (.enterFrom j n) = below j := by
  unfold PC.enterFrom
  split
  · rfl
  · rename_i h
    ext l
    cases l <;> simp [holdP]
    omega

theorem holdP_leaveFrom (a : A) (j n : ℕ) :
    holdP succ a (.leaveFrom j n) = insert (.offer a) (above j) := by
  unfold PC.leaveFrom
  split
  · rfl
  · rename_i h
    ext l
    cases l <;> simp [holdP_loop]
    omega

end Control

section Presentation

variable [DecidableEq A] (succ : Fin k ⊕ A → Fin k ⊕ A)

theorem below_succ (g : Fin k) :
    (below (g.val + 1) : Finset (Lock k A)) = insert (.gate g) (below g.val) := by
  ext l
  cases l <;> simp [Fin.ext_iff]
  omega

theorem above_succ (g : Fin k) :
    (above (g.val + 1) : Finset (Lock k A)) = (above g.val).erase (.gate g) := by
  ext l
  cases l <;> simp [Fin.ext_iff]
  omega

theorem above_zero : (above 0 : Finset (Lock k A)) = below k := by
  ext l
  cases l <;> simp

/-- The scripts as control automata, for a ring order without fixed points. -/
def pres (hfix : ∀ t, succ t ≠ t) : Presentation (Lock k A) (Fin k ⊕ A) (Ctl k A) where
  next
    | .inl i => nextF succ i
    | .inr a => nextP succ a
  prog
    | .inl i => progF succ i
    | .inr a => progP succ a
  hold
    | .inl i => holdF succ i
    | .inr a => holdP succ a
  prog_none := by
    rintro (i | a) c h <;> cases c <;> first | rfl | cases h
  prog_some := by
    rintro (i | a) c op d h <;> cases c <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      first
        | rfl
        | (simp only [progF_go, progP_loop, progP_enterFrom, progP_leaveFrom]
           first | rfl | simp [progP, enterOps, leaveOps, drop_finRange])
  hold_none := by
    rintro (i | a) c h <;> cases c <;> first | rfl | cases h
  hold_some := by
    rintro (i | a) c op d h <;> cases c <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      simp only [holdF_go, holdP_loop, holdP_enterFrom, holdP_leaveFrom] <;>
      ext l <;> cases l <;>
      simp [holdF, holdP, record, below_succ, above_succ, above_zero] <;>
      (rintro rfl h; exact hfix _ h.symm)
  release_mem := by
    rintro (i | a) c l d h <;> cases c <;>
      simp only [nextF, nextP, Option.some.injEq, Prod.mk.injEq, Op.release.injEq,
        reduceCtorEq, false_and] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [holdF, holdP]

end Presentation

section Root

variable [DecidableEq A] (succ : Fin k ⊕ A → Fin k ⊕ A)

/-- The first configuration: followers before their gates, pacers before every gate. -/
def init (x : Fin k → List A) (L : A → ℕ) : ∀ t, Ctl k A t
  | .inl i => FC.idle (x i)
  | .inr a => PC.enterFrom 0 (L a)

omit [DecidableEq A] in
theorem bodyP_eq (a : A) (n : ℕ) :
    bodyP succ a n =
      (List.replicate n (phase a)).flatten ++ (ringBlock succ (.inr a) ++ [.release (.offer a)]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bodyP, ih, List.replicate_succ]

variable (hfix : ∀ t, succ t ≠ t) (x : Fin k → List A) (L : A → ℕ)

include hfix

/-- The control automata present the scripts. -/
theorem prog_init (t : Fin k ⊕ A) :
    (pres succ hfix).prog t (init x L t) = scripts succ x L t := by
  rcases t with i | a
  · simp [pres, init, progF, restF, scripts, follower]
  · simp [pres, init, progP_enterFrom, enterOps, leaveOps, bodyP_eq, scripts, pacer]

theorem hold_init (t : Fin k ⊕ A) : (pres succ hfix).hold t (init x L t) = ∅ := by
  rcases t with i | a
  · rfl
  · simp only [pres, init, holdP_enterFrom]
    ext l
    cases l <;> simp

theorem rep_init : (pres succ hfix).Rep (init x L) (root (scripts succ x L)) :=
  Presentation.rep_root (prog_init succ hfix x L) (hold_init succ hfix x L)

/-- The scripts release only held locks. -/
theorem scripts_wf : WF (scripts succ x L) :=
  Presentation.wf_of (prog_init succ hfix x L) (hold_init succ hfix x L)

/-- The scripts end with no lock held. -/
theorem scripts_balanced : Balanced (scripts succ x L) :=
  Presentation.balanced_of (prog_init succ hfix x L) (hold_init succ hfix x L)

/-- No script acquires a lock that it holds. -/
theorem scripts_noReacquire : Reduction.NoReacquire (scripts succ x L) := by
  refine Presentation.noReacquire_of (prog_init succ hfix x L) (hold_init succ hfix x L) ?_
  rintro (i | a) c l d h <;> cases c <;>
    simp only [pres, nextF, nextP, Option.some.injEq, Prod.mk.injEq, Op.acquire.injEq,
      reduceCtorEq, false_and] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp [pres, holdF, holdP, hfix]

end Root

/-! ## Terminal configurations -/

section Terminal

variable [DecidableEq A] {succ : Fin k ⊕ A → Fin k ⊕ A} {hfix : ∀ t, succ t ≠ t}
  {c : ∀ t, Ctl k A t}

/-- Some thread holds the lock. -/
def Held (succ : Fin k ⊕ A → Fin k ⊕ A) (c : ∀ t, Ctl k A t) (l : Lock k A) : Prop :=
  (∃ i, l ∈ holdF succ i (c (.inl i))) ∨ ∃ a, l ∈ holdP succ a (c (.inr a))

/-- The next operation of a follower is a release. -/
def FC.Release : FC A → Prop
  | .has _ _ _ => True
  | .synced _ _ => True
  | .r2 _ => True
  | .r3 _ => True
  | .last _ => True
  | _ => False

/-- The next operation of a pacer is a release. -/
def PC.Release : PC k → Prop
  | .leave _ _ => True
  | .opening _ => True
  | .closing _ => True
  | .r2 => True
  | .r3 => True
  | .last => True
  | _ => False

/-- The lock that a follower is about to take. -/
def wantF (succ : Fin k ⊕ A → Fin k ⊕ A) (i : Fin k) : FC A → Option (Lock k A)
  | .idle _ => some (.gate i)
  | .want _ a _ => some (.offer a)
  | .sync _ _ => some .turn
  | .r0 _ => some (.ring (.inl i))
  | .r1 _ => some (.ring (succ (.inl i)))
  | _ => none

/-- The lock that a pacer is about to take. -/
def wantP (succ : Fin k ⊕ A → Fin k ⊕ A) (a : A) : PC k → Option (Lock k A)
  | .enter g _ => some (.gate g)
  | .close _ => some (.offer a)
  | .turn _ => some .turn
  | .offered _ => some (.offer a)
  | .r0 => some (.ring (.inr a))
  | .r1 => some (.ring (succ (.inr a)))
  | _ => none

theorem held_of_hold {t : Fin k ⊕ A} {l : Lock k A}
    (h : l ∈ (pres succ hfix).hold t (c t)) : Held succ c l := by
  rcases t with i | a
  · exact Or.inl ⟨i, h⟩
  · exact Or.inr ⟨a, h⟩

/-- In a terminal configuration a follower is not at a release, and the lock it is
about to take is held. -/
theorem terminalF (hterm : (pres succ hfix).lts.Terminal c) (i : Fin k) :
    ¬(c (.inl i)).Release ∧ ∀ l, wantF succ i (c (.inl i)) = some l → Held succ c l := by
  have key : ∀ op d, nextF succ i (c (.inl i)) = some (op, d) →
      ∃ l, op = .acquire l ∧ Held succ c l := by
    intro op d hn
    by_contra hcon
    exact hterm (.inl i) (Function.update c (.inl i) d)
      ⟨op, d, hn, rfl, fun l hl j hj => hcon ⟨l, hl, held_of_hold hj⟩⟩
  generalize c (.inl i) = f at key
  cases f <;> simp only [FC.Release, wantF, not_true_eq_false, not_false_eq_true, false_and,
    true_and, reduceCtorEq, Option.some.injEq, forall_eq', IsEmpty.forall_iff, implies_true]
  all_goals
    obtain ⟨l, hl, hheld⟩ := key _ _ rfl
    cases hl
    try exact hheld

/-- In a terminal configuration a pacer is not at a release, and the lock it is about
to take is held. -/
theorem terminalP (hterm : (pres succ hfix).lts.Terminal c) (a : A) :
    ¬(c (.inr a)).Release ∧ ∀ l, wantP succ a (c (.inr a)) = some l → Held succ c l := by
  have key : ∀ op d, nextP succ a (c (.inr a)) = some (op, d) →
      ∃ l, op = .acquire l ∧ Held succ c l := by
    intro op d hn
    by_contra hcon
    exact hterm (.inr a) (Function.update c (.inr a) d)
      ⟨op, d, hn, rfl, fun l hl j hj => hcon ⟨l, hl, held_of_hold hj⟩⟩
  generalize c (.inr a) = p at key
  cases p <;> simp only [PC.Release, wantP, not_true_eq_false, not_false_eq_true, false_and,
    true_and, reduceCtorEq, Option.some.injEq, forall_eq', IsEmpty.forall_iff, implies_true]
  all_goals
    obtain ⟨l, hl, hheld⟩ := key _ _ rfl
    cases hl
    try exact hheld

/-- A follower holds its ring lock and waits for the next one. -/
def FC.AtRing : FC A → Prop
  | .r1 _ => True
  | _ => False

/-- A pacer holds its ring lock and waits for the next one. -/
def PC.AtRing : PC k → Prop
  | .r1 => True
  | _ => False

/-- A thread holds its ring lock and waits for the next one. -/
def AtRing (c : ∀ t, Ctl k A t) : Fin k ⊕ A → Prop
  | .inl i => (c (.inl i)).AtRing
  | .inr a => (c (.inr a)).AtRing

/-- In a terminal configuration nobody holds the turn lock. -/
theorem not_held_turn (hterm : (pres succ hfix).lts.Terminal c) : ¬Held succ c .turn := by
  rintro (⟨i, hi⟩ | ⟨b, hb⟩)
  · obtain ⟨hr, -⟩ := terminalF hterm i
    cases hf : c (.inl i) <;> simp [hf, holdF, FC.Release] at hi hr
  · obtain ⟨hr, hw⟩ := terminalP hterm b
    cases hp : c (.inr b) <;> simp [hp, holdP, PC.Release] at hb hr
    rcases hw _ (by rw [hp]; rfl) with ⟨i, hi⟩ | ⟨b', hb'⟩
    · obtain ⟨hr', -⟩ := terminalF hterm i
      cases hf : c (.inl i) <;> simp [hf, holdF, FC.Release] at hi hr'
    · cases hp' : c (.inr b') <;> simp [hp', holdP] at hb'
      all_goals
        subst hb'
        rw [hp] at hp'
        cases hp'

/-- In a terminal configuration a held ring lock is held by its owner at the ring. -/
theorem atRing_of_held_ring (hterm : (pres succ hfix).lts.Terminal c) {t : Fin k ⊕ A}
    (h : Held succ c (.ring t)) : AtRing c t := by
  rcases h with ⟨i, hi⟩ | ⟨b, hb⟩
  · obtain ⟨hr, -⟩ := terminalF hterm i
    cases hf : c (.inl i) <;> simp [hf, holdF, FC.Release] at hi hr
    subst hi
    simp [AtRing, hf, FC.AtRing]
  · obtain ⟨hr, -⟩ := terminalP hterm b
    cases hp : c (.inr b) <;> simp [hp, holdP, PC.Release] at hb hr
    subst hb
    simp [AtRing, hp, PC.AtRing]

/-- In a terminal configuration a held offer lock is held by its pacer at the ring. -/
theorem atRing_of_held_offer (hterm : (pres succ hfix).lts.Terminal c) {a : A}
    (h : Held succ c (.offer a)) : (c (.inr a)).AtRing := by
  rcases h with ⟨i, hi⟩ | ⟨b, hb⟩
  · obtain ⟨hr, -⟩ := terminalF hterm i
    cases hf : c (.inl i) <;> simp [hf, holdF, FC.Release] at hi hr
  · obtain ⟨hr, hw⟩ := terminalP hterm b
    cases hp : c (.inr b) <;> simp [hp, holdP, PC.Release] at hb hr
    · exact absurd (hw _ (by rw [hp]; rfl)) (not_held_turn hterm)
    · have := atRing_of_held_ring hterm (hw _ (by rw [hp]; rfl))
      simp [AtRing, hp, PC.AtRing] at this
    · subst hb
      simp [hp, PC.AtRing]

/-- In a terminal configuration a held gate is held by its follower at a letter or at
the ring, or by a pacer on its way through the gates. -/
theorem of_held_gate (hterm : (pres succ hfix).lts.Terminal c) {g : Fin k}
    (h : Held succ c (.gate g)) :
    (c (.inl g)).AtRing ∨ (∃ pre a todo, c (.inl g) = .want pre a todo) ∨
      ∃ b g' n, c (.inr b) = .enter g' n ∧ g < g' := by
  rcases h with ⟨i, hi⟩ | ⟨b, hb⟩
  · obtain ⟨hr, hw⟩ := terminalF hterm i
    cases hf : c (.inl i) <;> simp [hf, holdF, FC.Release] at hi hr
    all_goals subst hi
    · exact Or.inr (Or.inl ⟨_, _, _, hf⟩)
    · exact absurd (hw _ (by rw [hf]; rfl)) (not_held_turn hterm)
    · have := atRing_of_held_ring hterm (hw _ (by rw [hf]; rfl))
      simp [AtRing, hf, FC.AtRing] at this
    · exact Or.inl (by simp [hf, FC.AtRing])
  · obtain ⟨hr, hw⟩ := terminalP hterm b
    cases hp : c (.inr b) <;> simp [hp, holdP, PC.Release] at hb hr
    · exact Or.inr (Or.inr ⟨b, _, _, hp, hb⟩)
    · have := atRing_of_held_offer hterm (hw _ (by rw [hp]; rfl))
      simp [hp, PC.AtRing] at this

/-- The ring passes on: the thread after a thread at the ring is at the ring. -/
theorem atRing_succ (hterm : (pres succ hfix).lts.Terminal c) {t : Fin k ⊕ A}
    (h : AtRing c t) : AtRing c (succ t) := by
  rcases t with i | a
  · obtain ⟨-, hw⟩ := terminalF hterm i
    cases hf : c (.inl i) <;> simp [AtRing, hf, FC.AtRing] at h
    exact atRing_of_held_ring hterm (hw _ (by rw [hf]; rfl))
  · obtain ⟨-, hw⟩ := terminalP hterm a
    cases hp : c (.inr a) <;> simp [AtRing, hp, PC.AtRing] at h
    exact atRing_of_held_ring hterm (hw _ (by rw [hp]; rfl))

/-- With no thread at the ring, a terminal configuration has no follower at a letter. -/
theorem follower_idle_or_done (hterm : (pres succ hfix).lts.Terminal c)
    (hno : ∀ t, ¬AtRing c t) (i : Fin k) :
    (∃ todo, c (.inl i) = .idle todo) ∨ ∃ pre, c (.inl i) = .done pre := by
  obtain ⟨hr, hw⟩ := terminalF hterm i
  cases hf : c (.inl i) <;> simp [hf, FC.Release] at hr ⊢
  · exact hno (.inr _) (atRing_of_held_offer hterm (hw _ (by rw [hf]; rfl)))
  · exact not_held_turn hterm (hw _ (by rw [hf]; rfl))
  · exact hno _ (atRing_of_held_ring hterm (hw _ (by rw [hf]; rfl)))
  · exact hno (.inl i) (by simp [AtRing, hf, FC.AtRing])

/-- With no thread at the ring, a terminal configuration has every pacer among the
gates or finished. -/
theorem pacer_enter_or_done (hterm : (pres succ hfix).lts.Terminal c)
    (hno : ∀ t, ¬AtRing c t) (a : A) :
    (∃ g n, c (.inr a) = .enter g n) ∨ c (.inr a) = .done := by
  obtain ⟨hr, hw⟩ := terminalP hterm a
  cases hp : c (.inr a) <;> simp [hp, PC.Release] at hr ⊢
  · exact hno (.inr a) (atRing_of_held_offer hterm (hw _ (by rw [hp]; rfl)))
  · exact not_held_turn hterm (hw _ (by rw [hp]; rfl))
  · exact hno (.inr a) (atRing_of_held_offer hterm (hw _ (by rw [hp]; rfl)))
  · exact hno _ (atRing_of_held_ring hterm (hw _ (by rw [hp]; rfl)))
  · exact hno (.inr a) (by simp [AtRing, hp, PC.AtRing])

/-- With no thread at the ring, no pacer of a terminal configuration is among the
gates: the pacer at the highest gate would wait for a follower. -/
theorem no_pacer_enter (hterm : (pres succ hfix).lts.Terminal c) (hno : ∀ t, ¬AtRing c t) :
    ∀ (m : ℕ) (a : A) (g : Fin k) (n : ℕ), k - g.val ≤ m → c (.inr a) ≠ .enter g n
  | 0, _, g, _, hm, _ => by omega
  | m + 1, a, g, n, hm, hp => by
    obtain ⟨-, hw⟩ := terminalP hterm a
    rcases of_held_gate hterm (hw _ (by rw [hp]; rfl)) with h | ⟨pre, b, todo, h⟩ | ⟨b, g', n', h, hlt⟩
    · exact hno (.inl g) h
    · rcases follower_idle_or_done hterm hno g with ⟨todo', h'⟩ | ⟨pre', h'⟩ <;>
        rw [h] at h' <;> cases h'
    · exact no_pacer_enter hterm hno m b g' n' (by have := Fin.lt_def.mp hlt; omega) h

/-- A terminal configuration with an unfinished thread has every thread at the ring. -/
theorem all_atRing (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    (hterm : (pres succ hfix).lts.Terminal c)
    (hlive : ∃ t, (pres succ hfix).next t (c t) ≠ none) : ∀ t, AtRing c t := by
  by_cases hsome : ∃ t, AtRing c t
  · obtain ⟨t₀, h₀⟩ := hsome
    intro t
    obtain ⟨n, rfl⟩ := hcyc t₀ t
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact atRing_succ hterm ih
  · exfalso
    have hno : ∀ t, ¬AtRing c t := fun t ht => hsome ⟨t, ht⟩
    have hpacer : ∀ a, c (.inr a) = .done := by
      intro a
      rcases pacer_enter_or_done hterm hno a with ⟨g, n, h⟩ | h
      · exact absurd h (no_pacer_enter hterm hno _ a g n le_rfl)
      · exact h
    have hfollower : ∀ i, ∃ pre, c (.inl i) = .done pre := by
      intro i
      rcases follower_idle_or_done hterm hno i with ⟨todo, h⟩ | h
      · obtain ⟨-, hw⟩ := terminalF hterm i
        rcases of_held_gate hterm (hw _ (by rw [h]; rfl)) with h' | ⟨pre, b, todo', h'⟩ |
          ⟨b, g', n', h', -⟩
        · simp [h, FC.AtRing] at h'
        · rw [h] at h'
          cases h'
        · rw [hpacer b] at h'
          cases h'
      · exact h
    obtain ⟨t, ht⟩ := hlive
    rcases t with i | a
    · obtain ⟨pre, h⟩ := hfollower i
      exact ht (by rw [h]; rfl)
    · exact ht (by rw [hpacer a]; rfl)

end Terminal

/-! ## The invariant -/

section Invariant

variable [DecidableEq A] {succ : Fin k ⊕ A → Fin k ⊕ A} {hfix : ∀ t, succ t ≠ t}

/-- The letters that a follower has passed. -/
def FC.acc : FC A → List A
  | .idle _ => []
  | .want pre _ _ => pre
  | .has pre a _ => pre ++ [a]
  | .sync pre _ => pre
  | .synced pre _ => pre
  | .r0 pre => pre
  | .r1 pre => pre
  | .r2 pre => pre
  | .r3 pre => pre
  | .last pre => pre
  | .done pre => pre

/-- The string of a follower. -/
def FC.word : FC A → List A
  | .idle todo => todo
  | .want pre a todo => pre ++ a :: todo
  | .has pre a todo => pre ++ a :: todo
  | .sync pre todo => pre ++ todo
  | .synced pre todo => pre ++ todo
  | .r0 pre => pre
  | .r1 pre => pre
  | .r2 pre => pre
  | .r3 pre => pre
  | .last pre => pre
  | .done pre => pre

/-- The follower holds its gate. -/
def FC.Active : FC A → Prop
  | .idle _ => False
  | .done _ => False
  | _ => True

/-- The pacer has taken gate `i`. -/
def PC.Passed (i : Fin k) : PC k → Prop
  | .enter g _ => i < g
  | _ => True

/-- The phases that a pacer has not opened yet. -/
def PC.rem : PC k → ℕ
  | .enter _ n => n
  | .close n => n
  | .leave _ n => n
  | .turn n => n + 1
  | .opening n => n + 1
  | .offered n => n
  | .closing n => n
  | _ => 0

omit [DecidableEq A] in
theorem FC.word_go (pre todo : List A) : (FC.go pre todo).word = pre ++ todo := by
  cases todo <;> simp [FC.go, FC.word]

omit [DecidableEq A] in
theorem FC.acc_go (pre todo : List A) : (FC.go pre todo).acc = pre := by
  cases todo <;> rfl

theorem PC.rem_loop (n : ℕ) : (PC.loop n : PC k).rem = n := by
  cases n <;> rfl

theorem PC.rem_enterFrom (j n : ℕ) : (PC.enterFrom j n : PC k).rem = n := by
  unfold PC.enterFrom
  split <;> rfl

theorem PC.rem_leaveFrom (j n : ℕ) : (PC.leaveFrom j n : PC k).rem = n := by
  unfold PC.leaveFrom
  split
  · rfl
  · exact PC.rem_loop n

omit [DecidableEq A] in
theorem PC.loop_ne_offered (n m : ℕ) : (PC.loop n : PC k) ≠ .offered m := by
  cases n <;> simp [PC.loop]

omit [DecidableEq A] in
theorem PC.enterFrom_ne_offered (j n m : ℕ) : (PC.enterFrom j n : PC k) ≠ .offered m := by
  unfold PC.enterFrom
  split <;> simp

omit [DecidableEq A] in
theorem PC.leaveFrom_ne_offered (j n m : ℕ) : (PC.leaveFrom j n : PC k) ≠ .offered m := by
  unfold PC.leaveFrom
  split
  · simp
  · exact PC.loop_ne_offered n m

omit [DecidableEq A] in
/-- A step of a follower keeps its string. -/
theorem nextF_word {i : Fin k} {f d : FC A} {op : Op (Lock k A)}
    (h : nextF succ i f = some (op, d)) : d.word = f.word := by
  cases f <;> simp only [nextF, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;>
    first
      | rfl
      | (rw [FC.word_go]; rfl)
      | simp [FC.word]

/-- An active follower holds its gate. -/
theorem gate_mem_of_active {i : Fin k} {f : FC A} (h : f.Active) :
    Lock.gate i ∈ holdF succ i f := by
  cases f <;> simp [FC.Active, holdF] at h ⊢

omit [DecidableEq A] in
/-- A step of a follower passes no letter, or takes an offer, or keeps the letters
passed. -/
theorem nextF_acc {i : Fin k} {f d : FC A} {op : Op (Lock k A)}
    (h : nextF succ i f = some (op, d)) (hd : d.Active) :
    d.acc = [] ∨ (∃ pre a todo, f = .want pre a todo ∧ d = .has pre a todo ∧
      op = .acquire (.offer a)) ∨ (f.Active ∧ d.acc = f.acc) := by
  cases f <;> simp only [nextF, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  case idle => exact Or.inl (FC.acc_go _ _)
  case want => exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl⟩)
  case synced => exact Or.inr (Or.inr ⟨by simp [FC.Active], FC.acc_go _ _⟩)
  case last => simp [FC.Active] at hd
  all_goals exact Or.inr (Or.inr ⟨by simp [FC.Active], rfl⟩)

omit [DecidableEq A] in
/-- A follower arrives at a letter from its gate or from the turn lock. -/
theorem nextF_want {i : Fin k} {f d : FC A} {op : Op (Lock k A)} {pre todo : List A} {b : A}
    (h : nextF succ i f = some (op, d)) (hd : d = .want pre b todo) :
    pre = [] ∨ ∃ t, f = .synced pre t := by
  subst hd
  cases f <;> simp only [nextF, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h
  case idle todo' =>
    obtain ⟨-, hgo⟩ := h
    cases todo' <;> simp only [FC.go, reduceCtorEq] at hgo
    injection hgo with h1
    exact Or.inl h1.symm
  case synced pre' todo' =>
    obtain ⟨-, hgo⟩ := h
    cases todo' <;> simp only [FC.go, reduceCtorEq] at hgo
    injection hgo with h1
    exact Or.inr ⟨_, by rw [h1]⟩

omit [DecidableEq A] in
/-- A step of a pacer takes gate `i` or keeps whether the pacer has taken it. -/
theorem nextP_passed {a : A} {i : Fin k} {p d : PC k} {op : Op (Lock k A)}
    (h : nextP succ a p = some (op, d)) (hd : d.Passed i) :
    p.Passed i ∨ op = .acquire (.gate i) := by
  cases p
  case enter g n =>
    simp only [nextP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases hig : i = g
    · exact Or.inr (by rw [hig])
    · left
      have hne := Fin.val_ne_of_ne hig
      have hi := i.isLt
      have hg := g.isLt
      unfold PC.enterFrom at hd
      split at hd
      · have hlt : i.val < g.val + 1 := hd
        exact Fin.lt_def.mpr (by omega)
      · exact Fin.lt_def.mpr (by omega)
  all_goals exact Or.inl (by simp [PC.Passed])

omit [DecidableEq A] in
/-- A step of a pacer opens an offer, or keeps the count of unopened phases and does
not arrive at an open offer. -/
theorem nextP_rem {a : A} {p d : PC k} {op : Op (Lock k A)}
    (h : nextP succ a p = some (op, d)) :
    (∃ n, p = .opening n ∧ d = .offered n) ∨ (d.rem = p.rem ∧ ∀ n, d ≠ .offered n) := by
  cases p <;> simp only [nextP, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h
  case enter => exact Or.inr ⟨PC.rem_enterFrom _ _, PC.enterFrom_ne_offered _ _⟩
  case close => exact Or.inr ⟨PC.rem_leaveFrom _ _, PC.leaveFrom_ne_offered _ _⟩
  case leave => exact Or.inr ⟨PC.rem_leaveFrom _ _, PC.leaveFrom_ne_offered _ _⟩
  case opening => exact Or.inl ⟨_, rfl, rfl⟩
  case closing => exact Or.inr ⟨PC.rem_loop _, PC.loop_ne_offered _⟩
  all_goals exact Or.inr ⟨rfl, fun n => by simp⟩

/-- A follower that started after every pacer had taken its gate. -/
def Clean (c : ∀ t, Ctl k A t) (i : Fin k) : Prop :=
  ∀ a, (c (.inr a)).Passed i

/-- The word `y` lists the phases opened so far: each pacer has `L a` phases in `y` and
ahead, each clean active follower has passed a subsequence of `y`, and a clean follower
at a letter has not used the phase that is open. -/
def Sound (L : A → ℕ) (c : ∀ t, Ctl k A t) (y : List A) : Prop :=
  (∀ a, y.count a + (c (.inr a)).rem = L a) ∧
    (∀ i, (c (.inl i)).Active → Clean c i → (c (.inl i)).acc <+ y) ∧
    ∀ a n, c (.inr a) = .offered n → ∃ y₀, y = y₀ ++ [a] ∧
      ∀ i pre b todo, c (.inl i) = .want pre b todo → Clean c i → pre <+ y₀

/-- The invariant of the reduction: each follower runs its string, and either some
pacer has finished or the opened phases form a sound word. -/
def Inv (x : Fin k → List A) (L : A → ℕ) (c : ∀ t, Ctl k A t) : Prop :=
  (∀ i, (c (.inl i)).word = x i) ∧ ((∃ a, c (.inr a) = .done) ∨ ∃ y, Sound L c y)

theorem upd_inl_same (c : ∀ t, Ctl k A t) (i : Fin k) (d : FC A) :
    Function.update c (.inl i) d (.inl i) = d :=
  Function.update_self ..

theorem upd_inl_ne (c : ∀ t, Ctl k A t) {i j : Fin k} (h : j ≠ i) (d : FC A) :
    Function.update c (.inl i) d (.inl j) = c (.inl j) :=
  Function.update_of_ne (fun e => h (Sum.inl.inj e)) ..

theorem upd_inl_inr (c : ∀ t, Ctl k A t) (i : Fin k) (d : FC A) (a : A) :
    Function.update c (.inl i) d (.inr a) = c (.inr a) :=
  Function.update_of_ne (by simp) ..

theorem upd_inr_same (c : ∀ t, Ctl k A t) (a : A) (d : PC k) :
    Function.update c (.inr a) d (.inr a) = d :=
  Function.update_self ..

theorem upd_inr_ne (c : ∀ t, Ctl k A t) {a b : A} (h : b ≠ a) (d : PC k) :
    Function.update c (.inr a) d (.inr b) = c (.inr b) :=
  Function.update_of_ne (fun e => h (Sum.inr.inj e)) ..

theorem upd_inr_inl (c : ∀ t, Ctl k A t) (a : A) (d : PC k) (i : Fin k) :
    Function.update c (.inr a) d (.inl i) = c (.inl i) :=
  Function.update_of_ne (by simp) ..

variable {x : Fin k → List A} {L : A → ℕ} {c : ∀ t, Ctl k A t}

/-- A step of a follower keeps the invariant. -/
theorem Inv.stepF (hinv : Inv x L c) (hex : (pres succ hfix).Exclusive c) {i : Fin k}
    {op : Op (Lock k A)} {d : FC A} (hn : nextF succ i (c (.inl i)) = some (op, d))
    (hen : ∀ l, op = .acquire l → ¬Held succ c l) :
    Inv x L (Function.update c (.inl i) d) := by
  obtain ⟨hword, hcount⟩ := hinv
  have hclean : ∀ j, Clean (Function.update c (.inl i) d) j ↔ Clean c j := fun j => by
    simp only [Clean, upd_inl_inr]
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [upd_inl_same]
      exact (nextF_word hn).trans (hword j)
    · rw [upd_inl_ne c hj]
      exact hword j
  · by_cases hdone : ∃ a, c (.inr a) = .done
    · obtain ⟨a, ha⟩ := hdone
      exact Or.inl ⟨a, by rw [upd_inl_inr]; exact ha⟩
    · obtain ⟨y, hC, hA, hB⟩ := hcount.resolve_left hdone
      refine Or.inr ⟨y, fun a => ?_, fun j hact hcl => ?_, fun a n ha => ?_⟩
      · rw [upd_inl_inr]
        exact hC a
      · by_cases hj : j = i
        · subst hj
          rw [upd_inl_same] at hact ⊢
          rcases nextF_acc hn hact with h0 | ⟨pre, a, todo, hf, rfl, rfl⟩ | ⟨hact', hacc⟩
          · rw [h0]
            exact List.nil_sublist _
          · have hcl' := (hclean j).mp hcl
            have hfree : ¬Held succ c (.offer a) := hen _ rfl
            have hgate : Lock.gate j ∈ holdF succ j (c (.inl j)) := by
              rw [hf]
              simp [holdF]
            have hpass := hcl' a
            cases hp : c (.inr a) with
            | enter g n =>
              rw [hp] at hpass
              have hmem : Lock.gate j ∈ holdP succ a (c (.inr a)) := by
                rw [hp]
                simpa [holdP] using Fin.lt_def.mp hpass
              exact absurd (hex (.inl j) (.inr a) (.gate j) hgate hmem) (by simp)
            | close n =>
              have hmem : Lock.gate j ∈ holdP succ a (c (.inr a)) := by
                rw [hp]
                simp [holdP]
              exact absurd (hex (.inl j) (.inr a) (.gate j) hgate hmem) (by simp)
            | offered n =>
              obtain ⟨y₀, rfl, hB'⟩ := hB a n hp
              exact (hB' j pre a todo hf hcl').append (List.Sublist.refl _)
            | done => exact absurd ⟨a, hp⟩ hdone
            | _ => exact absurd (Or.inr ⟨a, by rw [hp]; simp [holdP]⟩) hfree
          · rw [hacc]
            exact hA j hact' ((hclean j).mp hcl)
        · rw [upd_inl_ne c hj] at hact ⊢
          exact hA j hact ((hclean j).mp hcl)
      · rw [upd_inl_inr] at ha
        obtain ⟨y₀, rfl, hB'⟩ := hB a n ha
        refine ⟨y₀, rfl, fun j pre b todo hj hcl => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [upd_inl_same] at hj
          rcases nextF_want hn hj with rfl | ⟨t, hf⟩
          · exact List.nil_sublist _
          · have h1 : Lock.turn ∈ holdF succ j (c (.inl j)) := by
              rw [hf]
              simp [holdF]
            have h2 : Lock.turn ∈ holdP succ a (c (.inr a)) := by
              rw [ha]
              simp [holdP]
            exact absurd (hex (.inl j) (.inr a) .turn h1 h2) (by simp)
        · rw [upd_inl_ne c hji] at hj
          exact hB' j pre b todo hj ((hclean j).mp hcl)

/-- A step of a pacer keeps the invariant. -/
theorem Inv.stepP (hinv : Inv x L c) (hex : (pres succ hfix).Exclusive c) {a : A}
    {op : Op (Lock k A)} {d : PC k} (hn : nextP succ a (c (.inr a)) = some (op, d))
    (hen : ∀ l, op = .acquire l → ¬Held succ c l) :
    Inv x L (Function.update c (.inr a) d) := by
  obtain ⟨hword, hcount⟩ := hinv
  have hclean : ∀ i, (c (.inl i)).Active → Clean (Function.update c (.inr a) d) i →
      Clean c i := by
    intro i hact hcl b
    by_cases hb : b = a
    · subst hb
      have hpass := hcl b
      rw [upd_inr_same] at hpass
      rcases nextP_passed hn hpass with h | rfl
      · exact h
      · exact absurd (Or.inl ⟨i, gate_mem_of_active hact⟩) (hen _ rfl)
    · have hpass := hcl b
      rwa [upd_inr_ne c hb] at hpass
  refine ⟨fun i => by rw [upd_inr_inl]; exact hword i, ?_⟩
  rcases hcount with ⟨b, hb⟩ | ⟨y, hC, hA, hB⟩
  · have hba : b ≠ a := by
      rintro rfl
      rw [hb] at hn
      simp [nextP] at hn
    exact Or.inl ⟨b, by rw [upd_inr_ne c hba]; exact hb⟩
  · rcases nextP_rem hn with ⟨n, hp, rfl⟩ | ⟨hrem, hnot⟩
    · refine Or.inr ⟨y ++ [a], fun b => ?_, fun i hact hcl => ?_, fun b m hb => ?_⟩
      · by_cases hba : b = a
        · subst hba
          have := hC b
          rw [hp] at this
          rw [upd_inr_same]
          simp only [PC.rem, List.count_append, List.count_singleton_self] at this ⊢
          omega
        · have := hC b
          rw [upd_inr_ne c hba]
          simpa [List.count_append, List.count_singleton, Ne.symm hba] using this
      · rw [upd_inr_inl] at hact ⊢
        exact (hA i hact (hclean i hact hcl)).trans (List.sublist_append_left _ _)
      · by_cases hba : b = a
        · subst hba
          refine ⟨y, rfl, fun i pre b' todo hi hcl => ?_⟩
          rw [upd_inr_inl] at hi
          have hact : (c (.inl i)).Active := by
            rw [hi]
            simp [FC.Active]
          have := hA i hact (hclean i hact hcl)
          rwa [hi] at this
        · rw [upd_inr_ne c hba] at hb
          have h1 : Lock.turn ∈ holdP succ b (c (.inr b)) := by
            rw [hb]
            simp [holdP]
          have h2 : Lock.turn ∈ holdP succ a (c (.inr a)) := by
            rw [hp]
            simp [holdP]
          exact absurd (Sum.inr.inj (hex (.inr b) (.inr a) .turn h1 h2)) hba
    · refine Or.inr ⟨y, fun b => ?_, fun i hact hcl => ?_, fun b m hb => ?_⟩
      · by_cases hba : b = a
        · subst hba
          rw [upd_inr_same, hrem]
          exact hC b
        · rw [upd_inr_ne c hba]
          exact hC b
      · rw [upd_inr_inl] at hact ⊢
        exact hA i hact (hclean i hact hcl)
      · by_cases hba : b = a
        · subst hba
          rw [upd_inr_same] at hb
          exact absurd hb (hnot m)
        · rw [upd_inr_ne c hba] at hb
          obtain ⟨y₀, rfl, hB'⟩ := hB b m hb
          refine ⟨y₀, rfl, fun i pre b' todo hi hcl => ?_⟩
          rw [upd_inr_inl] at hi
          exact hB' i pre b' todo hi (hclean i (by rw [hi]; simp [FC.Active]) hcl)

/-- The first configuration satisfies the invariant with the empty word. -/
theorem inv_init (x : Fin k → List A) (L : A → ℕ) : Inv x L (init x L) :=
  ⟨fun _ => rfl, Or.inr ⟨[], fun a => by simp [init, PC.rem_enterFrom],
    fun i h => by simp [init, FC.Active] at h,
    fun a n h => absurd h (PC.enterFrom_ne_offered _ _ _)⟩⟩

/-- The invariant holds along every run. -/
theorem inv_reach (h : (pres succ hfix).lts.Reach (init x L) c) :
    Inv x L c ∧ (pres succ hfix).Exclusive c := by
  induction h with
  | refl => exact ⟨inv_init x L, Presentation.exclusive_of_empty (hold_init succ hfix x L)⟩
  | tail _ hstep ih =>
    obtain ⟨t, op, d, hn, rfl, hen⟩ := hstep
    have hen' : ∀ l, op = .acquire l → ¬Held succ _ l := fun l hl hheld => by
      rcases hheld with ⟨i, hi⟩ | ⟨a, ha⟩
      · exact hen l hl (.inl i) hi
      · exact hen l hl (.inr a) ha
    refine ⟨?_, ih.2.step ⟨op, d, hn, rfl, hen⟩⟩
    rcases t with i | a
    · exact ih.1.stepF ih.2 hn hen'
    · exact ih.1.stepP ih.2 hn hen'

/-- A reachable stuck state gives a common supersequence with the prescribed letter
counts: the order in which the phases opened. -/
theorem stuck_gives_supersequence (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (x : Fin k → List A) (L : A → ℕ)
    (h : ∃ s, system.Reach (root (scripts succ x L)) s ∧ Stuck system Final s) :
    ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y := by
  obtain ⟨c, hreach, hterm, hlive⟩ :=
    (Presentation.stuck_reachable_iff (rep_init succ hfix x L)).mp h
  obtain ⟨⟨hword, hcount⟩, -⟩ := inv_reach hreach
  have hring := all_atRing hcyc hterm hlive
  have hP : ∀ a, c (.inr a) = .r1 := fun a => by
    have := hring (.inr a)
    cases hp : c (.inr a) <;> simp [AtRing, hp, PC.AtRing] at this ⊢
  have hF : ∀ i, c (.inl i) = .r1 (x i) := fun i => by
    have := hring (.inl i)
    have hw := hword i
    cases hf : c (.inl i) <;> simp [AtRing, hf, FC.AtRing, FC.word] at this hw ⊢
    exact hw
  rcases hcount with ⟨a, ha⟩ | ⟨y, hC, hA, -⟩
  · rw [hP a] at ha
    cases ha
  · refine ⟨y, fun a => ?_, fun i => ?_⟩
    · have := hC a
      rw [hP a] at this
      simpa [PC.rem] using this
    · have := hA i (by rw [hF i]; simp [FC.Active]) (fun a => by rw [hP a]; simp [PC.Passed])
      rwa [hF i] at this

end Invariant

/-! ## Forward: a supersequence schedules the phases -/

section Forward

variable [DecidableEq A] {succ : Fin k ⊕ A → Fin k ⊕ A} {hfix : ∀ t, succ t ≠ t}

/-- A configuration from the control states of the followers and of the pacers. -/
def mk (f : Fin k → FC A) (p : A → PC k) : ∀ t, Ctl k A t
  | .inl i => f i
  | .inr a => p a

theorem update_mk_inr (f : Fin k → FC A) (p : A → PC k) (b : A) (d : PC k) :
    Function.update (mk f p) (.inr b) d = mk f (Function.update p b d) := by
  funext t
  rcases t with i | a
  · exact upd_inr_inl _ _ _ _
  · by_cases h : a = b
    · subst h
      simp [mk]
    · rw [upd_inr_ne _ h]
      simp [mk, Function.update_of_ne h]

omit [DecidableEq A] in
theorem init_eq_mk (x : Fin k → List A) (L : A → ℕ) :
    init x L = mk (fun i => .idle (x i)) (fun a => .enterFrom 0 (L a)) := by
  funext t
  rcases t with i | a <;> rfl

/-- The string after the phase of `b`: a leading `b` is passed. -/
def dropHead (b : A) : List A → List A
  | [] => []
  | a :: t => if a = b then t else a :: t

/-- The passed part after the phase of `b`. -/
def preAdv (b : A) (pre : List A) : List A → List A
  | [] => pre
  | a :: _ => if a = b then pre ++ [a] else pre

/-- A follower inside the phase of `b`: past the offer if its letter is `b`. -/
def mid (b : A) (pre : List A) : List A → FC A
  | [] => .r0 pre
  | a :: t => if a = b then .sync (pre ++ [a]) t else .want pre a t

/-- What is left of a string after the phases of `y`, each passing a leading match. -/
def residual : List A → List A → List A
  | w, [] => w
  | w, b :: y => residual (dropHead b w) y

/-- A subsequence of `y` is used up by the phases of `y`. -/
theorem residual_eq_nil : ∀ (y w : List A), w <+ y → residual w y = []
  | [], w, h => by simpa [residual] using h
  | b :: y, w, h => by
    rw [residual]
    apply residual_eq_nil y
    cases w with
    | nil => exact List.nil_sublist _
    | cons a t =>
      by_cases hab : a = b
      · subst hab
        simpa [dropHead] using List.cons_sublist_cons.mp h
      · simp only [dropHead, hab, if_false]
        rcases List.sublist_cons_iff.mp h with h' | ⟨r, hr, -⟩
        · exact h'
        · exact absurd (List.cons.inj hr).1 hab

theorem holdF_mid (i : Fin k) (b : A) (pre todo : List A) :
    holdF succ i (mid b pre todo) = {.gate i} := by
  cases todo with
  | nil => rfl
  | cons a t =>
    simp only [mid]
    split <;> rfl

/-- One operation of a follower before a run. -/
theorem stepF_run {i : Fin k} {free : Lock k A → Prop} {f d e : FC A} {op : Op (Lock k A)}
    (hn : nextF succ i f = some (op, d))
    (hfree : ∀ l, op = .acquire l → free l ∧ l ∉ holdF succ i f)
    (rest : Presentation.LocalRun (pres succ hfix) (.inl i) free d e) :
    Presentation.LocalRun (pres succ hfix) (.inl i) free f e :=
  .head hn hfree rest

/-- One operation of a pacer before a run. -/
theorem stepP_run {a : A} {free : Lock k A → Prop} {p d e : PC k} {op : Op (Lock k A)}
    (hn : nextP succ a p = some (op, d))
    (hfree : ∀ l, op = .acquire l → free l ∧ l ∉ holdP succ a p)
    (rest : Presentation.LocalRun (pres succ hfix) (.inr a) free d e) :
    Presentation.LocalRun (pres succ hfix) (.inr a) free p e :=
  .head hn hfree rest

/-- A follower takes its gate. -/
theorem run_gate (i : Fin k) (todo : List A) :
    Presentation.LocalRun (pres succ hfix) (.inl i) (· = .gate i) (FC.idle todo)
      (FC.go [] todo) := by
  refine stepF_run (d := FC.go [] todo) rfl (fun l hl => ?_) (.refl _)
  cases hl
  exact ⟨rfl, by simp [holdF]⟩

/-- A follower whose letter is `b` passes the offer of `b`. -/
theorem run_accept (i : Fin k) (b : A) (pre todo : List A) :
    Presentation.LocalRun (pres succ hfix) (.inl i) (· = .offer b) (FC.go pre todo)
      (mid b pre todo) := by
  cases todo with
  | nil => exact .refl _
  | cons a t =>
    by_cases hab : a = b
    · subst hab
      simp only [mid, if_true, FC.go]
      refine stepF_run (d := FC.has pre a t) rfl (fun l hl => ?_)
        (stepF_run (d := FC.sync (pre ++ [a]) t) rfl (fun l hl => ?_) (.refl _))
      · cases hl
        exact ⟨rfl, by simp [holdF]⟩
      · cases hl
    · simp only [mid, hab, if_false, FC.go]
      exact .refl _

/-- A follower that passed the offer of `b` passes the turn lock. -/
theorem run_sync (i : Fin k) (b : A) (pre todo : List A) :
    Presentation.LocalRun (pres succ hfix) (.inl i) (· = .turn) (mid b pre todo)
      (FC.go (preAdv b pre todo) (dropHead b todo)) := by
  cases todo with
  | nil => exact .refl _
  | cons a t =>
    by_cases hab : a = b
    · subst hab
      simp only [mid, preAdv, dropHead, if_true]
      refine stepF_run (d := FC.synced (pre ++ [a]) t) rfl (fun l hl => ?_)
        (stepF_run (d := FC.go (pre ++ [a]) t) rfl (fun l hl => ?_) (.refl _))
      · cases hl
        exact ⟨rfl, by simp [holdF]⟩
      · cases hl
    · simp only [mid, preAdv, dropHead, hab, if_false, FC.go]
      exact .refl _

/-- A follower takes its ring lock. -/
theorem run_ringF (i : Fin k) (pre : List A) :
    Presentation.LocalRun (pres succ hfix) (.inl i) (· = .ring (.inl i)) (FC.r0 pre)
      (FC.r1 pre) := by
  refine stepF_run (d := FC.r1 pre) rfl (fun l hl => ?_) (.refl _)
  cases hl
  exact ⟨rfl, by simp [holdF]⟩

/-- A pacer takes the gates from `j` on. -/
theorem run_enter (a : A) (n : ℕ) : ∀ (m j : ℕ), k - j ≤ m →
    Presentation.LocalRun (pres succ hfix) (.inr a)
      (fun l => (∃ g, l = .gate g) ∨ l = .offer a) (PC.enterFrom j n) (PC.close n)
  | 0, j, hm => by
    have hj : ¬j < k := by omega
    simp only [PC.enterFrom, hj, dite_false]
    exact .refl _
  | m + 1, j, hm => by
    by_cases hj : j < k
    · have h1 : (PC.enterFrom j n : PC k) = PC.enter ⟨j, hj⟩ n := by simp [PC.enterFrom, hj]
      rw [h1]
      refine stepP_run (d := PC.enterFrom (j + 1) n) rfl (fun l hl => ?_)
        (run_enter a n m (j + 1) (by omega))
      cases hl
      exact ⟨Or.inl ⟨_, rfl⟩, by simp [holdP]⟩
    · simp only [PC.enterFrom, hj, dite_false]
      exact .refl _

/-- A pacer returns the gates from `j` on. -/
theorem run_leave (a : A) (n : ℕ) : ∀ (m j : ℕ), k - j ≤ m →
    Presentation.LocalRun (pres succ hfix) (.inr a)
      (fun l => (∃ g, l = .gate g) ∨ l = .offer a) (PC.leaveFrom j n) (PC.loop n)
  | 0, j, hm => by
    have hj : ¬j < k := by omega
    simp only [PC.leaveFrom, hj, dite_false]
    exact .refl _
  | m + 1, j, hm => by
    by_cases hj : j < k
    · have h1 : (PC.leaveFrom j n : PC k) = PC.leave ⟨j, hj⟩ n := by simp [PC.leaveFrom, hj]
      rw [h1]
      refine stepP_run (d := PC.leaveFrom (j + 1) n) rfl (fun l hl => ?_)
        (run_leave a n m (j + 1) (by omega))
      cases hl
    · simp only [PC.leaveFrom, hj, dite_false]
      exact .refl _

/-- A pacer starts: every gate, the offer, and the gates back. -/
theorem run_start (a : A) (n : ℕ) :
    Presentation.LocalRun (pres succ hfix) (.inr a)
      (fun l => (∃ g, l = .gate g) ∨ l = .offer a) (PC.enterFrom 0 n) (PC.loop n) := by
  refine (run_enter a n k 0 (Nat.sub_le k 0)).trans
    (stepP_run (d := PC.leaveFrom 0 n) rfl (fun l hl => ?_) (run_leave a n k 0 (Nat.sub_le k 0)))
  cases hl
  exact ⟨Or.inr rfl, by simp [holdP]⟩

/-- A pacer opens a phase. -/
theorem run_open (b : A) (n : ℕ) :
    Presentation.LocalRun (pres succ hfix) (.inr b) (· = .turn) (PC.loop (n + 1))
      (PC.offered n) := by
  refine stepP_run (p := PC.turn n) (d := PC.opening n) rfl (fun l hl => ?_)
    (stepP_run (d := PC.offered n) rfl (fun l hl => ?_) (.refl _))
  · cases hl
    exact ⟨rfl, by simp [holdP]⟩
  · cases hl

/-- A pacer closes a phase. -/
theorem run_close (b : A) (n : ℕ) :
    Presentation.LocalRun (pres succ hfix) (.inr b) (· = .offer b) (PC.offered n)
      (PC.loop n) := by
  refine stepP_run (d := PC.closing n) rfl (fun l hl => ?_)
    (stepP_run (d := PC.loop n) rfl (fun l hl => ?_) (.refl _))
  · cases hl
    exact ⟨rfl, by simp [holdP]⟩
  · cases hl

/-- A pacer takes its ring lock. -/
theorem run_ringP (a : A) :
    Presentation.LocalRun (pres succ hfix) (.inr a) (· = .ring (.inr a)) (PC.r0 : PC k)
      PC.r1 := by
  refine stepP_run (d := PC.r1) rfl (fun l hl => ?_) (.refl _)
  cases hl
  exact ⟨rfl, by simp [holdP]⟩

variable [Fintype A]

/-- Between phases: each follower at its next letter, each pacer with `cnt a` phases
left. -/
def cfg (pre todo : Fin k → List A) (cnt : A → ℕ) : ∀ t, Ctl k A t :=
  mk (fun i => .go (pre i) (todo i)) (fun a => .loop (cnt a))

/-- Every pacer starts while the followers wait. -/
theorem reach_pacers (x : Fin k → List A) (L : A → ℕ) :
    (pres succ hfix).lts.Reach (init x L)
      (mk (fun i => .idle (x i)) (fun a => .loop (L a))) := by
  rw [init_eq_mk]
  refine Presentation.reach_all _ _
    (fun t l => match t with
      | .inl _ => False
      | .inr a => (∃ g, l = Lock.gate g) ∨ l = Lock.offer a) ?_ ?_
  · rintro (i | a)
    · exact .refl _
    · exact run_start a (L a)
  · rintro (i | a) l hl (j | b) hne
    · exact hl.elim
    · exact hl.elim
    · simp [mk, pres, holdF]
    · have hba : a ≠ b := fun h => hne (by rw [h])
      rcases hl with ⟨g, rfl⟩ | rfl
      · simp [mk, pres, holdP_enterFrom, holdP_loop]
      · simp [mk, pres, holdP_enterFrom, holdP_loop, hba]

/-- Every follower takes its gate. -/
theorem reach_gates (x : Fin k → List A) (cnt : A → ℕ) :
    (pres succ hfix).lts.Reach (mk (fun i => .idle (x i)) (fun a => .loop (cnt a)))
      (cfg (fun _ => []) x cnt) := by
  refine Presentation.reach_all _ _
    (fun t l => match t with
      | .inl i => l = Lock.gate i
      | .inr _ => False) ?_ ?_
  · rintro (i | a)
    · exact run_gate i (x i)
    · exact .refl _
  · rintro (i | a) l hl (j | b) hne
    · subst hl
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact ⟨by simp [mk, pres, holdF], by simp [cfg, mk, pres, holdF_go, hij]⟩
    · subst hl
      simp [cfg, mk, pres, holdP_loop]
    · exact hl.elim
    · exact hl.elim

/-- One phase of the pacer of `b`: every follower whose letter is `b` passes it. -/
theorem reach_letter (b : A) (n : ℕ) (pre todo : Fin k → List A) (cnt : A → ℕ)
    (hb : cnt b = n + 1) :
    (pres succ hfix).lts.Reach (cfg pre todo cnt)
      (cfg (fun i => preAdv b (pre i) (todo i)) (fun i => dropHead b (todo i))
        (fun a => if a = b then n else cnt a)) := by
  have s1 : (pres succ hfix).lts.Reach (cfg pre todo cnt)
      (mk (fun i => .go (pre i) (todo i))
        (fun a => if a = b then .offered n else .loop (cnt a))) := by
    refine Presentation.reach_all _ _
      (fun t l => match t with
        | .inl _ => False
        | .inr a => a = b ∧ l = Lock.turn) ?_ ?_
    · rintro (i | a)
      · exact .refl _
      · by_cases hab : a = b
        · subst hab
          simp only [cfg, mk, if_true, hb]
          exact (run_open a n).mono fun l hl => ⟨by trivial, hl⟩
        · simp only [cfg, mk, hab, if_false]
          exact .refl _
    · rintro (i | a) l hl (j | a') hne
      · exact hl.elim
      · exact hl.elim
      · obtain ⟨-, rfl⟩ := hl
        simp [cfg, mk, pres, holdF_go]
      · obtain ⟨rfl, rfl⟩ := hl
        have ha' : a' ≠ a := fun h => hne (by rw [h])
        simp [cfg, mk, pres, holdP_loop, ha']
  have s2 : (pres succ hfix).lts.Reach
      (mk (fun i => .go (pre i) (todo i))
        (fun a => if a = b then .offered n else .loop (cnt a)))
      (mk (fun i => mid b (pre i) (todo i))
        (fun a => if a = b then .offered n else .loop (cnt a))) := by
    refine Presentation.reach_all _ _
      (fun t l => match t with
        | .inl _ => l = Lock.offer b
        | .inr _ => False) ?_ ?_
    · rintro (i | a)
      · exact run_accept i b (pre i) (todo i)
      · exact .refl _
    · rintro (i | a) l hl (j | a') hne
      · subst hl
        simp [mk, pres, holdF_go, holdF_mid]
      · subst hl
        by_cases ha' : a' = b
        · simp [mk, pres, ha', holdP]
        · simp [mk, pres, ha', holdP_loop, Ne.symm ha']
      · exact hl.elim
      · exact hl.elim
  have s3 : (pres succ hfix).lts.Reach
      (mk (fun i => mid b (pre i) (todo i))
        (fun a => if a = b then .offered n else .loop (cnt a)))
      (mk (fun i => mid b (pre i) (todo i))
        (fun a => .loop (if a = b then n else cnt a))) := by
    refine Presentation.reach_all _ _
      (fun t l => match t with
        | .inl _ => False
        | .inr a => a = b ∧ l = Lock.offer b) ?_ ?_
    · rintro (i | a)
      · exact .refl _
      · by_cases hab : a = b
        · subst hab
          simp only [mk, if_true]
          exact (run_close a n).mono fun l hl => ⟨by trivial, hl⟩
        · simp only [mk, hab, if_false]
          exact .refl _
    · rintro (i | a) l hl (j | a') hne
      · exact hl.elim
      · exact hl.elim
      · obtain ⟨-, rfl⟩ := hl
        simp [mk, pres, holdF_mid]
      · obtain ⟨rfl, rfl⟩ := hl
        have ha' : a' ≠ a := fun h => hne (by rw [h])
        simp [mk, pres, holdP_loop, ha', Ne.symm ha']
  have s4 : (pres succ hfix).lts.Reach
      (mk (fun i => mid b (pre i) (todo i))
        (fun a => .loop (if a = b then n else cnt a)))
      (cfg (fun i => preAdv b (pre i) (todo i)) (fun i => dropHead b (todo i))
        (fun a => if a = b then n else cnt a)) := by
    refine Presentation.reach_all _ _
      (fun t l => match t with
        | .inl _ => l = Lock.turn
        | .inr _ => False) ?_ ?_
    · rintro (i | a)
      · exact run_sync i b (pre i) (todo i)
      · exact .refl _
    · rintro (i | a) l hl (j | a') hne
      · subst hl
        simp [cfg, mk, pres, holdF_go, holdF_mid]
      · subst hl
        simp [cfg, mk, pres, holdP_loop]
      · exact hl.elim
      · exact hl.elim
  exact s1.trans (s2.trans (s3.trans s4))

/-- The phases of `y` in order: each follower is left with the residual of its string. -/
theorem reach_word : ∀ (y : List A) (pre todo : Fin k → List A),
    ∃ pre', (pres succ hfix).lts.Reach (cfg pre todo fun a => y.count a)
      (cfg pre' (fun i => residual (todo i) y) fun _ => 0)
  | [], pre, todo => ⟨pre, by simpa [residual] using LTS.Reach.refl (pres succ hfix).lts _⟩
  | b :: y, pre, todo => by
    obtain ⟨pre', h⟩ := reach_word y (fun i => preAdv b (pre i) (todo i))
      (fun i => dropHead b (todo i))
    refine ⟨pre', (reach_letter b (y.count b) pre todo (fun a => (b :: y).count a)
      (by simp)).trans ?_⟩
    have hcnt : (fun a => if a = b then y.count b else (b :: y).count a) = fun a => y.count a := by
      funext a
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    rw [hcnt]
    exact h

/-- Followers and pacers take their ring locks. -/
theorem reach_ring (pre : Fin k → List A) :
    (pres succ hfix).lts.Reach (cfg pre (fun _ => []) fun _ => 0)
      (mk (fun i => .r1 (pre i)) fun _ => .r1) := by
  refine Presentation.reach_all _ _ (fun t l => l = Lock.ring t) ?_ ?_
  · rintro (i | a)
    · exact run_ringF i (pre i)
    · exact run_ringP a
  · rintro t l rfl (j | b) hne
    · simp [cfg, mk, pres, FC.go, holdF, Ne.symm hne]
    · simp [cfg, mk, pres, PC.loop, holdP, Ne.symm hne]

omit [Fintype A] in
/-- With every thread at the ring, each waits for the next: no thread can move. -/
theorem terminal_ring (pre : Fin k → List A) :
    (pres succ hfix).lts.Terminal (mk (fun i => .r1 (pre i)) fun _ => .r1) := by
  have hheld : ∀ u, Lock.ring u ∈
      (pres succ hfix).hold u (mk (fun i => FC.r1 (pre i)) (fun _ => PC.r1) u) := by
    rintro (j | b) <;> simp [pres, mk, holdF, holdP]
  rintro (i | a) c' ⟨op, d, hn, -, hen⟩
  · simp only [pres, mk, nextF, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, -⟩ := hn
    exact hen _ rfl _ (hheld _)
  · simp only [pres, mk, nextP, Option.some.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, -⟩ := hn
    exact hen _ rfl _ (hheld _)

/-- A common supersequence with the prescribed letter counts gives a reachable stuck
state: the phases open in its order and every thread ends at the ring. -/
theorem supersequence_gives_stuck [Nonempty (Fin k ⊕ A)] (hfix : ∀ t, succ t ≠ t)
    (x : Fin k → List A) (L : A → ℕ)
    (h : ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y) :
    ∃ s, system.Reach (root (scripts succ x L)) s ∧ Stuck system Final s := by
  obtain ⟨y, hcount, hsub⟩ := h
  obtain ⟨pre', hword⟩ := reach_word (succ := succ) (hfix := hfix) y (fun _ => []) x
  refine (Presentation.stuck_reachable_iff (rep_init succ hfix x L)).mpr
    ⟨mk (fun i => .r1 (pre' i)) (fun _ => .r1), ?_, terminal_ring pre', ?_⟩
  · have hL : L = fun a => y.count a := funext fun a => (hcount a).symm
    have hres : (fun i => residual (x i) y) = fun _ => [] :=
      funext fun i => residual_eq_nil y (x i) (hsub i)
    rw [hres] at hword
    subst hL
    exact (reach_pacers x _).trans ((reach_gates x _).trans (hword.trans (reach_ring pre')))
  · obtain ⟨t⟩ := ‹Nonempty (Fin k ⊕ A)›
    exact ⟨t, by rcases t with i | a <;> simp [pres, mk, nextF, nextP]⟩

end Forward

/-! ## The equivalence -/

section Main

variable [DecidableEq A] [Fintype A]

/-- Stuck reachability of the scripts is the existence of a common supersequence with
the prescribed letter counts. -/
theorem stuck_iff_supersequence [Nonempty (Fin k ⊕ A)] {succ : Fin k ⊕ A → Fin k ⊕ A}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    (x : Fin k → List A) (L : A → ℕ) :
    (∃ s, system.Reach (root (scripts succ x L)) s ∧ Stuck system Final s) ↔
      ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y :=
  ⟨stuck_gives_supersequence hfix hcyc x L, supersequence_gives_stuck hfix x L⟩

/-- Deadlock freedom of the scripts is the absence of such a supersequence. -/
theorem deadlockFree_iff_no_supersequence [Nonempty (Fin k ⊕ A)]
    {succ : Fin k ⊕ A → Fin k ⊕ A} (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') (x : Fin k → List A) (L : A → ℕ) :
    DeadlockFree system Final (root (scripts succ x L)) ↔
      ¬∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y := by
  rw [← stuck_iff_supersequence hfix hcyc]
  constructor
  · rintro hfree ⟨s, hreach, hterm, hfin⟩
    exact hfin (hfree hreach hterm)
  · intro hno s hreach hterm
    by_contra hfin
    exact hno ⟨s, hreach, hterm, hfin⟩

/-- The locks as a sum: gates, ring locks, offers and the turn lock. -/
def lockEquiv : Lock k A ≃ Fin k ⊕ (Fin k ⊕ A) ⊕ A ⊕ Unit where
  toFun
    | .gate i => .inl i
    | .ring t => .inr (.inl t)
    | .offer a => .inr (.inr (.inl a))
    | .turn => .inr (.inr (.inr ()))
  invFun
    | .inl i => .gate i
    | .inr (.inl t) => .ring t
    | .inr (.inr (.inl a)) => .offer a
    | .inr (.inr (.inr _)) => .turn
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance : Fintype (Lock k A) :=
  Fintype.ofEquiv _ lockEquiv.symm

omit [DecidableEq A] in
/-- The lock count depends only on the number of strings and the alphabet size. -/
theorem card_lock : Fintype.card (Lock k A) = 2 * k + 2 * Fintype.card A + 1 := by
  rw [Fintype.card_congr lockEquiv]
  simp
  omega

omit [DecidableEq A] in
/-- A finite thread set with at least two threads has a ring order: a successor
without fixed points that reaches every thread from every thread. -/
theorem exists_ring (h : 2 ≤ k + Fintype.card A) :
    ∃ succ : Fin k ⊕ A → Fin k ⊕ A,
      (∀ t, succ t ≠ t) ∧ ∀ t t', ∃ n, succ^[n] t = t' := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (Fin k ⊕ A) = m + 2 :=
    ⟨k + Fintype.card A - 2, by simp; omega⟩
  let e : Fin k ⊕ A ≃ Fin (m + 2) := Fintype.equivFinOfCardEq hm
  have hmove : ∀ u : Fin (m + 2), finRotate (m + 2) u ≠ u := fun u =>
    Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ u)
  have hiter : ∀ (n : ℕ) (t : Fin k ⊕ A),
      (fun t => e.symm (finRotate (m + 2) (e t)))^[n] t =
        e.symm ((finRotate (m + 2) ^ n) (e t)) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply]
  refine ⟨fun t => e.symm (finRotate (m + 2) (e t)), fun t ht => ?_, fun t t' => ?_⟩
  · exact hmove (e t) (by simpa using congrArg e ht)
  · obtain ⟨n, hn⟩ := isCycle_finRotate.exists_pow_eq (hmove (e t)) (hmove (e t'))
    exact ⟨n, by rw [hiter, hn, Equiv.symm_apply_apply]⟩

/-- The reduction, for at least two threads: one ring order serves every instance. The
scripts over 2k + 2|A| + 1 locks are `WF`, `Balanced` and free of re-acquires of a held
lock, and a stuck state is reachable exactly when the strings have a common
supersequence with the prescribed letter counts. -/
theorem exists_ring_scripts (h : 2 ≤ k + Fintype.card A) :
    ∃ succ : Fin k ⊕ A → Fin k ⊕ A, ∀ (x : Fin k → List A) (L : A → ℕ),
      WF (scripts succ x L) ∧ Balanced (scripts succ x L) ∧
        Reduction.NoReacquire (scripts succ x L) ∧
        ((∃ s, system.Reach (root (scripts succ x L)) s ∧ Stuck system Final s) ↔
          ∃ y : List A, (∀ a, y.count a = L a) ∧ ∀ i, x i <+ y) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := k) (A := A) h
  have hne : Nonempty (Fin k ⊕ A) := by
    rw [← Fintype.card_pos_iff]
    simp
    omega
  exact ⟨succ, fun x L => ⟨scripts_wf succ hfix x L, scripts_balanced succ hfix x L,
    scripts_noReacquire succ hfix x L, stuck_iff_supersequence hfix hcyc x L⟩⟩

end Main

end Minerva.Process.Deadlock.Supersequence

/-- info: 'Minerva.Process.Deadlock.Supersequence.follower_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.follower_length

/-- info: 'Minerva.Process.Deadlock.Supersequence.pacer_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.pacer_length

/-- info: 'Minerva.Process.Deadlock.Supersequence.gate_mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.gate_mem_below

/-- info: 'Minerva.Process.Deadlock.Supersequence.ring_not_mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.ring_not_mem_below

/-- info: 'Minerva.Process.Deadlock.Supersequence.offer_not_mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.offer_not_mem_below

/-- info: 'Minerva.Process.Deadlock.Supersequence.turn_not_mem_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.turn_not_mem_below

/-- info: 'Minerva.Process.Deadlock.Supersequence.gate_mem_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.gate_mem_above

/-- info: 'Minerva.Process.Deadlock.Supersequence.ring_not_mem_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.ring_not_mem_above

/-- info: 'Minerva.Process.Deadlock.Supersequence.offer_not_mem_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.offer_not_mem_above

/-- info: 'Minerva.Process.Deadlock.Supersequence.turn_not_mem_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.turn_not_mem_above

/-- info: 'Minerva.Process.Deadlock.Supersequence.progF_go' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.progF_go

/-- info: 'Minerva.Process.Deadlock.Supersequence.holdF_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.holdF_go

/-- info: 'Minerva.Process.Deadlock.Supersequence.progP_loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.progP_loop

/-- info: 'Minerva.Process.Deadlock.Supersequence.holdP_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.holdP_loop

/-- info: 'Minerva.Process.Deadlock.Supersequence.drop_finRange' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.drop_finRange

/-- info: 'Minerva.Process.Deadlock.Supersequence.drop_finRange_of_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.drop_finRange_of_le

/-- info: 'Minerva.Process.Deadlock.Supersequence.progP_enterFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.progP_enterFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.progP_leaveFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.progP_leaveFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.holdP_enterFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.holdP_enterFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.holdP_leaveFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.holdP_leaveFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.below_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.below_succ

/-- info: 'Minerva.Process.Deadlock.Supersequence.above_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.above_succ

/-- info: 'Minerva.Process.Deadlock.Supersequence.above_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.above_zero

/-- info: 'Minerva.Process.Deadlock.Supersequence.bodyP_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.bodyP_eq

/-- info: 'Minerva.Process.Deadlock.Supersequence.prog_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.prog_init

/-- info: 'Minerva.Process.Deadlock.Supersequence.hold_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.hold_init

/-- info: 'Minerva.Process.Deadlock.Supersequence.rep_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.rep_init

/-- info: 'Minerva.Process.Deadlock.Supersequence.scripts_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.scripts_wf

/-- info: 'Minerva.Process.Deadlock.Supersequence.scripts_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.scripts_balanced

/-- info: 'Minerva.Process.Deadlock.Supersequence.scripts_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.scripts_noReacquire

/-- info: 'Minerva.Process.Deadlock.Supersequence.held_of_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.held_of_hold

/-- info: 'Minerva.Process.Deadlock.Supersequence.terminalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.terminalF

/-- info: 'Minerva.Process.Deadlock.Supersequence.terminalP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.terminalP

/-- info: 'Minerva.Process.Deadlock.Supersequence.not_held_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.not_held_turn

/-- info: 'Minerva.Process.Deadlock.Supersequence.atRing_of_held_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.atRing_of_held_ring

/-- info: 'Minerva.Process.Deadlock.Supersequence.atRing_of_held_offer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.atRing_of_held_offer

/-- info: 'Minerva.Process.Deadlock.Supersequence.of_held_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.of_held_gate

/-- info: 'Minerva.Process.Deadlock.Supersequence.atRing_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.atRing_succ

/-- info: 'Minerva.Process.Deadlock.Supersequence.follower_idle_or_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.follower_idle_or_done

/-- info: 'Minerva.Process.Deadlock.Supersequence.pacer_enter_or_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.pacer_enter_or_done

/-- info: 'Minerva.Process.Deadlock.Supersequence.no_pacer_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.no_pacer_enter

/-- info: 'Minerva.Process.Deadlock.Supersequence.all_atRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.all_atRing

/-- info: 'Minerva.Process.Deadlock.Supersequence.FC.word_go' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.FC.word_go

/-- info: 'Minerva.Process.Deadlock.Supersequence.FC.acc_go' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.FC.acc_go

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.rem_loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.rem_loop

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.rem_enterFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.rem_enterFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.rem_leaveFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.rem_leaveFrom

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.loop_ne_offered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.loop_ne_offered

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.enterFrom_ne_offered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.enterFrom_ne_offered

/-- info: 'Minerva.Process.Deadlock.Supersequence.PC.leaveFrom_ne_offered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.PC.leaveFrom_ne_offered

/-- info: 'Minerva.Process.Deadlock.Supersequence.nextF_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.nextF_word

/-- info: 'Minerva.Process.Deadlock.Supersequence.gate_mem_of_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.gate_mem_of_active

/-- info: 'Minerva.Process.Deadlock.Supersequence.nextF_acc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.nextF_acc

/-- info: 'Minerva.Process.Deadlock.Supersequence.nextF_want' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.nextF_want

/-- info: 'Minerva.Process.Deadlock.Supersequence.nextP_passed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.nextP_passed

/-- info: 'Minerva.Process.Deadlock.Supersequence.nextP_rem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.nextP_rem

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inl_same' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inl_same

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inl_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inl_ne

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inl_inr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inl_inr

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inr_same' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inr_same

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inr_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inr_ne

/-- info: 'Minerva.Process.Deadlock.Supersequence.upd_inr_inl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.upd_inr_inl

/-- info: 'Minerva.Process.Deadlock.Supersequence.Inv.stepF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.Inv.stepF

/-- info: 'Minerva.Process.Deadlock.Supersequence.Inv.stepP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.Inv.stepP

/-- info: 'Minerva.Process.Deadlock.Supersequence.inv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.inv_init

/-- info: 'Minerva.Process.Deadlock.Supersequence.inv_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.inv_reach

/-- info: 'Minerva.Process.Deadlock.Supersequence.stuck_gives_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.stuck_gives_supersequence

/-- info: 'Minerva.Process.Deadlock.Supersequence.update_mk_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.update_mk_inr

/-- info: 'Minerva.Process.Deadlock.Supersequence.init_eq_mk' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.init_eq_mk

/-- info: 'Minerva.Process.Deadlock.Supersequence.residual_eq_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.residual_eq_nil

/-- info: 'Minerva.Process.Deadlock.Supersequence.holdF_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.holdF_mid

/-- info: 'Minerva.Process.Deadlock.Supersequence.stepF_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.stepF_run

/-- info: 'Minerva.Process.Deadlock.Supersequence.stepP_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.stepP_run

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_gate

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_accept

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_sync' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_sync

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_ringF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_ringF

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_enter

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_leave

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_start

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_open

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_close

/-- info: 'Minerva.Process.Deadlock.Supersequence.run_ringP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.run_ringP

/-- info: 'Minerva.Process.Deadlock.Supersequence.reach_pacers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.reach_pacers

/-- info: 'Minerva.Process.Deadlock.Supersequence.reach_gates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.reach_gates

/-- info: 'Minerva.Process.Deadlock.Supersequence.reach_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.reach_letter

/-- info: 'Minerva.Process.Deadlock.Supersequence.reach_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.reach_word

/-- info: 'Minerva.Process.Deadlock.Supersequence.reach_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.reach_ring

/-- info: 'Minerva.Process.Deadlock.Supersequence.terminal_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.terminal_ring

/-- info: 'Minerva.Process.Deadlock.Supersequence.supersequence_gives_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.supersequence_gives_stuck

/-- info: 'Minerva.Process.Deadlock.Supersequence.stuck_iff_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.stuck_iff_supersequence

/-- info: 'Minerva.Process.Deadlock.Supersequence.deadlockFree_iff_no_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.deadlockFree_iff_no_supersequence

/-- info: 'Minerva.Process.Deadlock.Supersequence.card_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.card_lock

/-- info: 'Minerva.Process.Deadlock.Supersequence.exists_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.exists_ring

/-- info: 'Minerva.Process.Deadlock.Supersequence.exists_ring_scripts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Supersequence.exists_ring_scripts

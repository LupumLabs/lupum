import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Residue windows: windows below `max(2, ⌈log₂ μ⌉)` lose closed behavior

## The question

A program appends bits to a word whose length modulo `μ` is the start `c`. The first stage
writes one bit, a literal or one input coordinate, and reads no residue. Each later stage
selects a width, one or two, from a window of its recent receipts, and a block of that many
bits from the window and the immutable input `x : Fin m → Bool`; a stage that succeeds returns
the new length modulo `μ` as its receipt. Every write spends one unit of allowance. Two
programs are equivalent when they append the same word and end with the same tag from every
start, input and allowance. The report proves on paper that the least window `v` at which
every full-history program has a window-`v` equivalent is `max(2, ⌈log₂ μ⌉)`. Do smaller
windows fail?

Yes, for the cases of the lower half: window one fails for every `μ ≥ 2`
(`not_saturates_one`), window two for every `μ ≥ 5` (`not_saturates_two`), both at every
arity, and every window with `2 ^ v < μ` fails at every arity with `μ ≤ 2 ^ 2 ^ m`
(`not_saturates_of_lt`).

## What the module owns

Model. `receipts μ c row` is `r₀ = c + 1` followed by the receipt after each width of `row`
(`bump`; `true` is width two), and `window v j r` is the last `min v j` of `r₀, ..., r_(j-1)`,
oldest first. `Identifies μ v k rows`: these windows separate the starts at every stage
`1 ≤ j ≤ k`. A `Stage μ m` has a fixed `Op`, a width table `wide` on the window and a bit
table `block` on the window and the input; a `Program μ m` has a first stage, an `Op` and a
literal or one coordinate (`Bool ⊕ Fin m`), and a list of later stages. `later v x stages h a`
runs the later stages from the receipts `h`, latest first: a stage reads `h.take v`, selects
its whole block (`bits`), writes the prefix of it that the allowance permits, ends `exhausted`
if that prefix is short, and otherwise applies its operation (`close`) and pushes its receipt.
`run v P c x a` adds the first stage, whose receipt is `c + 1`; allowance zero exhausts before
it. `cutAt a` is the observation at allowance `a` of a full-allowance result. `Saturates μ m v`:
every program `P`, read with full history (window `P.stages.length`), has a window-`v`
equivalent of the same arity.

What a program may depend on. A width table sees the window, at most `v` receipts, and its stage
index, since every stage carries its own tables; a bit table sees these and `x`. Tables are
arbitrary functions, so a table reading a subset of the window, or one name twice, is among
them. No table sees the start before the first receipt, the allowance, earlier bits, expired
receipts or a register. This is the prompt's model, no weaker.

Theorems. `run_cut`: every allowance observes the cut of the full-allowance run.
`merge_absorbing`: the rest of a run depends on the receipts only through the window.
`Saturates.mono`: wider windows saturate when narrower ones do. `not_identifies_endpoint`: rows
of `μ - 1` stages with `μ - 1 - c` doubles on start `c` do not identify the starts when
`2 ^ v < μ`. `not_saturates_one`, `not_saturates_two`, `not_saturates_of_lt` as above.
`unit_window_one`: a program whose widths are all one has a window-one equivalent.

Private steps. `realize`, the necessity half of the prompt's finite constraint model: if a
window-`v` program `Q` is equivalent to a target that completes with first bit zero, then every
stage of `Q` appends, its width rows (`rowOf`) have the target's row sums, equal windows select
equal widths, and equal windows at the last stage write equal last bits. `card_le_of_final`:
rows of one length and one final receipt have at most `2 ^ v` last windows. `table` builds the
full-history targets from tables on the stage and the start, read off the oldest receipt.

Shapes against the intake. The first stage is `Op × (Bool ⊕ Fin m)`, not
`Op × Option (Fin m) × Bool`, so no component is ignored. Tables receive the window latest
first (`h.take v`); `window` keeps the intake's oldest-first order, and `window_trail` relates
the two. `merge_absorbing` is stated on `later`, the run from any stage on.

## Proof

`run_cut` couples two allowances stage by stage: a stage selects its block before writing, so
the smaller allowance writes a prefix of the same block. `merge_absorbing`: equal windows give
equal widths and blocks, and pushing equal receipts keeps the windows equal. For a window-`v`
equivalent `Q` of a completing target, the full-allowance run of `Q` completes, so every
operation appends; its word is `out`, and the windows it reads are those of `receipts` on its
width row (`window_trail`).

Immediate scope. Starts `0` and `1` write a zero and then zero blocks of widths `22` and `11`.
Row sums force two later stages and these rows in any equivalent, and both starts hold receipt
`3` before the last stage, where their widths differ.

Five starts. The lengths `9, 7, 5, 5` on starts `0` to `3`, `9` on `μ - 1` and `5` elsewhere
force four later stages, the rows `2222` on `0` and `μ - 1` and `1111` on the other starts but
`1`, whose row is one of the six permutations of `2211`. Each meets the report's conflict:
equal windows of two receipts with unequal widths, or with unequal last bits on starts `3` and
`μ - 1`. The receipts are computed in `ZMod μ` for every `μ ≥ 5`, with `μ - 1 = -1`.

Endpoint packing. Start `c` writes `2 μ - 1 - c` bits, the last `f c x` for distinct Boolean
functions `f c` of the input, which exist when `μ ≤ 2 ^ 2 ^ m`. Every final receipt is
`2 μ - 1`. Equal windows at the last stage of `Q` write equal last bits, so the last windows
are distinct; a last window is fixed by the final receipt and the last `min v k` widths, so
`μ ≤ 2 ^ v`. This needs no forced stage count. `not_identifies_endpoint` is the same count.

`unit_window_one`: with widths one the receipts at stage `i` are `r, r - 1, ..., r - i` for the
latest receipt `r`, and the window-one program rebuilds them from `r` and `i`.

## Non-claims

The upper half (`identifies_sharp`, `saturates_sharp`, `saturates_iff`), the backward router
and the finite core of Theorem 4 are not here: nothing here says that `max(2, ⌈log₂ μ⌉)`
receipts suffice. Below the arity `μ ≤ 2 ^ 2 ^ m` only windows one and two are excluded here;
the fixed-arity values beyond `μ = 8` are open (Q453). No claim about shipped code: the shipped
cell is `μ = 2`, width one, window one, where `runHistory_eq` of
`Minerva.Verification.Vave.SequenceReadout` shows that windows collapse. This research leaf does
not import it; `unit_window_one` is stated in the pure model only, and no bridge to
`runHistory_eq` is stated.

## Citations

The report `_report.typ`, 14 November 2026: Lemma 1 (absorbing merge), Theorem 6
(common-endpoint witness), "Immediate scope as a regression control" and "The five-start
literal-bit obstruction". The intake
`2026-11-14-sharp-history-windows-for-residue-controlled-blocks-intake.typ`, 14 November
2026, which gives the statement shapes, and the prompt of the same date, which fixes the
model. Register item O132.
-/

namespace Minerva.Experiments.ResidueWindow

/-! ## Receipts and windows -/

/-- The receipt after a stage: the previous receipt plus the stage's width, two for `true`. -/
def bump {μ : ℕ} (r : ZMod μ) (wide : Bool) : ZMod μ :=
  r + if wide then 2 else 1

/-- The receipts of a width row from start `c`: `r₀ = c + 1`, then one after each stage. -/
def receipts (μ : ℕ) (c : Fin μ) (row : List Bool) : List (ZMod μ) :=
  row.scanl bump (((c : ℕ) : ZMod μ) + 1)

/-- The window of stage `j`: the last `min v j` of the receipts `r₀, ..., r_(j-1)`, oldest
first. -/
def window {μ : ℕ} (v j : ℕ) (r : List (ZMod μ)) : List (ZMod μ) :=
  (r.take j).drop (j - v)

/-- Width rows of a common length `k` identify the starts at window `v`: at every later stage
the windows of distinct starts differ. -/
def Identifies (μ v k : ℕ) (rows : Fin μ → List Bool) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → Function.Injective fun c => window v j (receipts μ c (rows c))

/-! ## Programs and runs -/

/-- The fixed operation of a stage, applied after its last write. -/
inductive Op
  | append
  | refuse
  | fault
  deriving DecidableEq

/-- The terminal tag of a run. -/
inductive Ending
  | completed
  | refused
  | faulted
  | exhausted
  deriving DecidableEq

/-- A later stage: its fixed operation, its width table on the window (`true` is width two)
and its bit table on the window and the input. A width-one stage writes the first bit. -/
structure Stage (μ m : ℕ) where
  op : Op
  wide : List (ZMod μ) → Bool
  block : List (ZMod μ) → (Fin m → Bool) → Bool × Bool

/-- A program: the first stage, an operation and a literal or one input coordinate, and the
later stages in order. -/
structure Program (μ m : ℕ) where
  first : Op × (Bool ⊕ Fin m)
  stages : List (Stage μ m)

/-- The block a stage writes: one bit, or two for width two. -/
def bits (wide : Bool) (b : Bool × Bool) : List Bool :=
  if wide then [b.1, b.2] else [b.1]

/-- The end of a stage whose block `z` was written in full: an append continues with the rest
of the run, a refusal or fault stops after `z`. -/
def close : Op → List Bool → Ending × List Bool → Ending × List Bool
  | .append, z, r => (r.1, z ++ r.2)
  | .refuse, z, _ => (.refused, z)
  | .fault, z, _ => (.faulted, z)

/-- The later stages at window `v` on input `x`, from the receipts `h` so far, latest first,
with allowance `a`. A stage reads `h.take v`, selects its whole block, writes as much of it as
the allowance permits, and on success pushes its receipt. -/
def later {μ m : ℕ} (v : ℕ) (x : Fin m → Bool) :
    List (Stage μ m) → List (ZMod μ) → ℕ → Ending × List Bool
  | [], _, _ => (.completed, [])
  | s :: rest, h, a =>
    if a < (bits (s.wide (h.take v)) (s.block (h.take v) x)).length then
      (.exhausted, (bits (s.wide (h.take v)) (s.block (h.take v) x)).take a)
    else
      close s.op (bits (s.wide (h.take v)) (s.block (h.take v) x))
        (later v x rest (bump (h.headD 0) (s.wide (h.take v)) :: h)
          (a - (bits (s.wide (h.take v)) (s.block (h.take v) x)).length))

/-- The run at window `v` from start `c` on input `x` with allowance `a`: the terminal tag and
the appended word. The first stage writes without reading a residue; its receipt is `c + 1`. -/
def run {μ m : ℕ} (v : ℕ) (P : Program μ m) (c : Fin μ) (x : Fin m → Bool) (a : ℕ) :
    Ending × List Bool :=
  if a = 0 then (.exhausted, [])
  else close P.first.1 [P.first.2.elim id x]
    (later v x P.stages [((c : ℕ) : ZMod μ) + 1] (a - 1))

/-- The observation at allowance `a` of a full-allowance result. -/
def cutAt (a : ℕ) (r : Ending × List Bool) : Ending × List Bool :=
  if a < r.2.length then (.exhausted, r.2.take a) else r

/-- Window `v` saturates arity `m`: every full-history program has a window-`v` equivalent. -/
def Saturates (μ m v : ℕ) : Prop :=
  ∀ P : Program μ m, ∃ Q : Program μ m, ∀ c x a, run v Q c x a = run P.stages.length P c x a

variable {μ m v w : ℕ}

/-! ## Allowance -/

private theorem bits_length (wide : Bool) (b : Bool × Bool) :
    (bits wide b).length = if wide then 2 else 1 := by
  cases wide <;> rfl

private theorem bits_length_le (wide : Bool) (b : Bool × Bool) : (bits wide b).length ≤ 2 := by
  cases wide <;> simp [bits]

private theorem cutAt_close_lt (op : Op) (z : List Bool) (r : Ending × List Bool) {a : ℕ}
    (ha : a < z.length) : cutAt a (close op z r) = (.exhausted, z.take a) := by
  cases op with
  | append =>
    have h1 : a < (z ++ r.2).length := by simp; omega
    simp only [close, cutAt, h1, if_true, List.take_append, Nat.sub_eq_zero_of_le ha.le,
      List.take_zero, List.append_nil]
  | refuse => simp [close, cutAt, ha]
  | fault => simp [close, cutAt, ha]

private theorem cutAt_close (op : Op) (z : List Bool) (r : Ending × List Bool) {a : ℕ}
    (ha : z.length ≤ a) : cutAt a (close op z r) = close op z (cutAt (a - z.length) r) := by
  cases op with
  | append =>
    obtain ⟨e, y⟩ := r
    by_cases hy : a - z.length < y.length
    · have h1 : a < (z ++ y).length := by simp; omega
      simp only [close, cutAt, if_pos h1, if_pos hy, List.take_append,
        List.take_of_length_le ha]
    · have h1 : ¬ a < (z ++ y).length := by simp; omega
      simp only [close, cutAt, if_neg h1, if_neg hy]
  | refuse => simp [close, cutAt, Nat.not_lt.mpr ha]
  | fault => simp [close, cutAt, Nat.not_lt.mpr ha]

private theorem later_cut (v : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)) (a N : ℕ), 2 * stages.length ≤ N →
      later v x stages h a = cutAt a (later v x stages h N)
  | [], h, a, N, _ => by simp [later, cutAt]
  | s :: rest, h, a, N, hN => by
    simp only [later]
    generalize hz : bits (s.wide (h.take v)) (s.block (h.take v) x) = z
    have hz2 : z.length ≤ 2 := hz ▸ bits_length_le _ _
    generalize bump (h.headD 0) (s.wide (h.take v)) :: h = h'
    simp only [List.length_cons] at hN
    rw [if_neg (by omega : ¬ N < z.length)]
    by_cases ha : a < z.length
    · rw [if_pos ha, cutAt_close_lt _ _ _ ha]
    · rw [if_neg ha, cutAt_close _ _ _ (by omega),
        later_cut v x rest h' (a - z.length) (N - z.length) (by omega)]

/-- **The cut by allowance.** The observation at allowance `a` is the full-allowance result cut
to `a` writes, ending `exhausted` when that is short of the full word. One plus twice the number
of later stages is a full allowance. -/
theorem run_cut (v : ℕ) (P : Program μ m) (c : Fin μ) (x : Fin m → Bool) (a : ℕ) :
    run v P c x a = cutAt a (run v P c x (1 + 2 * P.stages.length)) := by
  simp only [run, if_neg (by omega : ¬ 1 + 2 * P.stages.length = 0)]
  by_cases ha : a = 0
  · rw [if_pos ha, cutAt_close_lt _ _ _ (by simp [ha])]
    simp [ha]
  · rw [if_neg ha, cutAt_close _ _ _ (by simp; omega), List.length_singleton,
      later_cut v x P.stages _ (a - 1) (1 + 2 * P.stages.length - 1) (by omega)]

/-! ## The absorbing merge -/

private theorem take_push {h h' : List (ZMod μ)} (hw : h.take v = h'.take v) (b : Bool) :
    (bump (h.headD 0) b :: h).take v = (bump (h'.headD 0) b :: h').take v := by
  cases v with
  | zero => simp
  | succ v =>
    have hd : h.headD 0 = h'.headD 0 := by
      cases h <;> cases h' <;> simp_all
    have ht : h.take v = h'.take v := by
      have := congrArg (List.take v) hw
      simpa [List.take_take] using this
    simp only [List.take_succ_cons, hd, ht]

/-- **The absorbing merge.** From any stage on, the run depends on the receipts so far only
through the window: equal windows give the same remaining word and tag at every allowance. -/
theorem merge_absorbing (v : ℕ) (x : Fin m → Bool) (stages : List (Stage μ m)) (a : ℕ)
    {h h' : List (ZMod μ)} (hw : h.take v = h'.take v) :
    later v x stages h a = later v x stages h' a := by
  induction stages generalizing h h' a with
  | nil => rfl
  | cons s rest ih =>
    simp only [later]
    rw [ih _ (take_push hw (s.wide (h.take v))), hw]

/-! ## Wider windows -/

/-- A stage at window `v` read through a wider window: its tables see the first `v` receipts
of what they are given. -/
private def restrict (v : ℕ) (s : Stage μ m) : Stage μ m where
  op := s.op
  wide w := s.wide (w.take v)
  block w x := s.block (w.take v) x

private theorem later_restrict (hvw : v ≤ w) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)) (a : ℕ),
      later w x (stages.map (restrict v)) h a = later v x stages h a
  | [], _, _ => rfl
  | s :: rest, h, a => by
    simp only [List.map_cons, later, restrict, List.take_take, Nat.min_eq_left hvw,
      later_restrict hvw x rest]

/-- A window that saturates, every wider window saturates. -/
theorem Saturates.mono (hs : Saturates μ m v) (hvw : v ≤ w) : Saturates μ m w := by
  intro P
  obtain ⟨Q, hQ⟩ := hs P
  refine ⟨⟨Q.first, Q.stages.map (restrict v)⟩, fun c x a => ?_⟩
  rw [← hQ c x a]
  simp only [run, later_restrict hvw]

/-! ## Width rows of a run -/

/-- The widths a program selects from the receipts `h`, latest first. They read no input and no
allowance. -/
private def wrow (v : ℕ) : List (Stage μ m) → List (ZMod μ) → List Bool
  | [], _ => []
  | s :: rest, h => s.wide (h.take v) :: wrow v rest (bump (h.headD 0) (s.wide (h.take v)) :: h)

/-- The receipts, latest first, after the given stages all succeed. -/
private def trail (v : ℕ) : List (Stage μ m) → List (ZMod μ) → List (ZMod μ)
  | [], h => h
  | s :: rest, h => trail v rest (bump (h.headD 0) (s.wide (h.take v)) :: h)

/-- The word the given stages write when every stage succeeds. -/
private def out (v : ℕ) (x : Fin m → Bool) : List (Stage μ m) → List (ZMod μ) → List Bool
  | [], _ => []
  | s :: rest, h => bits (s.wide (h.take v)) (s.block (h.take v) x) ++
      out v x rest (bump (h.headD 0) (s.wide (h.take v)) :: h)

private theorem out_of_later (v : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)) (a : ℕ) (z : List Bool),
      2 * stages.length ≤ a → later v x stages h a = (.completed, z) → z = out v x stages h
  | [], h, a, z, _, hr => by simp [later] at hr; simp [out, hr]
  | s :: rest, h, a, z, ha, hr => by
    simp only [later] at hr
    have hz2 := bits_length_le (s.wide (h.take v)) (s.block (h.take v) x)
    simp only [List.length_cons] at ha
    rw [if_neg (by omega)] at hr
    generalize hr' : later v x rest _ _ = r at hr
    obtain ⟨e, y⟩ := r
    cases hop : s.op <;> simp only [hop, close, Prod.mk.injEq, reduceCtorEq, false_and] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [out]
    rw [out_of_later v x rest _ _ y (by omega) hr']

private theorem wrow_length (v : ℕ) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)), (wrow v stages h).length = stages.length
  | [], _ => rfl
  | s :: rest, h => by simp [wrow, wrow_length v rest]

private theorem out_length (v : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)),
      (out v x stages h).length = stages.length + (wrow v stages h).count true
  | [], _ => rfl
  | s :: rest, h => by
    simp only [out, wrow, List.length_append, out_length v x rest, bits_length, List.count_cons,
      List.length_cons]
    cases s.wide (h.take v) <;> simp <;> omega

private theorem out_congr (v : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) {h h' : List (ZMod μ)}, h.take v = h'.take v →
      out v x stages h = out v x stages h'
  | [], _, _, _ => rfl
  | s :: rest, h, h', hw => by
    simp only [out]
    rw [out_congr v x rest (take_push hw (s.wide (h.take v))), hw]

private theorem out_append (v : ℕ) (x : Fin m → Bool) :
    ∀ (pre post : List (Stage μ m)) (h : List (ZMod μ)),
      out v x (pre ++ post) h = out v x pre h ++ out v x post (trail v pre h)
  | [], post, h => by simp [out, trail]
  | s :: pre, post, h => by simp [out, trail, out_append v x pre post]

private theorem wrow_append (v : ℕ) :
    ∀ (pre post : List (Stage μ m)) (h : List (ZMod μ)),
      wrow v (pre ++ post) h = wrow v pre h ++ wrow v post (trail v pre h)
  | [], post, h => by simp [wrow, trail]
  | s :: pre, post, h => by simp [wrow, trail, wrow_append v pre post]

private theorem scanl_head {α β : Type*} (f : β → α → β) (b : β) (l : List α) :
    l.scanl f b = b :: (l.scanl f b).tail := by
  cases l <;> simp [List.scanl_cons]

private theorem trail_reverse (v : ℕ) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)),
      (trail v stages h).reverse = h.reverse ++ ((wrow v stages h).scanl bump (h.headD 0)).tail
  | [], h => by simp [trail, wrow]
  | s :: rest, h => by
    simp only [trail, wrow, trail_reverse v rest, List.reverse_cons, List.scanl_cons,
      List.tail_cons, List.headD_cons, List.append_assoc, List.singleton_append]
    rw [← scanl_head]

private theorem scanl_take {α β : Type*} (f : β → α → β) :
    ∀ (l : List α) (b : β) (j : ℕ), (l.scanl f b).take (j + 1) = (l.take j).scanl f b
  | [], b, j => by simp
  | a :: l, b, 0 => by simp [List.scanl_cons]
  | a :: l, b, j + 1 => by
    simp only [List.scanl_cons, List.take_succ_cons, scanl_take f l (f b a) j]

/-- The receipts a run holds before stage `j`, through the window, are the window of stage
`j + 1` of the receipts of its width row, reversed. -/
private theorem window_trail (v : ℕ) (stages : List (Stage μ m)) (r : ZMod μ) {j : ℕ}
    (hj : j ≤ stages.length) :
    (trail v (stages.take j) [r]).take v =
      (window v (j + 1) ((wrow v stages [r]).scanl bump r)).reverse := by
  have hrow : (wrow v stages [r]).take j = wrow v (stages.take j) [r] := by
    conv_lhs => rw [← List.take_append_drop j stages]
    rw [wrow_append, List.take_left' (by simp [wrow_length, hj])]
  have htr : trail v (stages.take j) [r] =
      (((wrow v stages [r]).scanl bump r).take (j + 1)).reverse := by
    rw [scanl_take, hrow, ← List.reverse_reverse (trail v _ [r]), trail_reverse]
    simp only [List.reverse_singleton, List.headD_cons, List.singleton_append]
    rw [← scanl_head]
  rw [htr, List.take_reverse, window]
  congr 3
  simp [wrow_length]
  omega

private theorem wrow_getElem? (v : ℕ) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)) (j : ℕ),
      (wrow v stages h)[j]? = stages[j]?.map fun s => s.wide ((trail v (stages.take j) h).take v)
  | [], _, _ => by simp [wrow]
  | s :: rest, h, 0 => by simp [wrow, trail]
  | s :: rest, h, j + 1 => by simp [wrow, trail, wrow_getElem? v rest]

private theorem out_getLast? (v : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (h : List (ZMod μ)), stages ≠ [] →
      ∃ y, (out v x stages h).getLast? = some y
  | [], _, hne => absurd rfl hne
  | s :: rest, h, _ => by
    simp only [out, List.getLast?_append]
    cases hb : s.wide (h.take v) <;>
      cases (out v x rest (bump (h.headD 0) (s.wide (h.take v)) :: h)).getLast? <;>
        simp [bits]

/-- The width row of `Q` from start `c` at window `v`. -/
private def rowOf (v : ℕ) (Q : Program μ m) (c : Fin μ) : List Bool :=
  wrow v Q.stages [((c : ℕ) : ZMod μ) + 1]

/-- **Necessity of the fiber conditions.** If `Q` at window `v` is equivalent to a target that
completes with first bit zero and later word `z c x`, then every stage of `Q` appends, its
width rows have the row sums of `z`, equal windows select equal widths, and equal windows at
the last stage write equal last bits. -/
private theorem realize {K k : ℕ} {Q P : Program μ m}
    (hQ : ∀ c x a, run v Q c x a = run K P c x a)
    {z : Fin μ → (Fin m → Bool) → List Bool}
    (hP : ∀ c x a, 1 + 2 * k ≤ a → run K P c x a = (.completed, false :: z c x)) :
    (∀ c, (rowOf v Q c).length = Q.stages.length) ∧
    (∀ c x, Q.stages.length + (rowOf v Q c).count true = (z c x).length) ∧
    (∀ c d j, j < Q.stages.length →
      window v (j + 1) (receipts μ c (rowOf v Q c)) =
        window v (j + 1) (receipts μ d (rowOf v Q d)) →
      (rowOf v Q c)[j]? = (rowOf v Q d)[j]?) ∧
    (∀ c d, window v Q.stages.length (receipts μ c (rowOf v Q c)) =
        window v Q.stages.length (receipts μ d (rowOf v Q d)) →
      ∀ x, (z c x).getLast? = (z d x).getLast?) := by
  have hz : ∀ c x, z c x = out v x Q.stages [((c : ℕ) : ZMod μ) + 1] := by
    intro c x
    have h1 := hQ c x (1 + 2 * (k + Q.stages.length))
    rw [hP c x _ (by omega)] at h1
    simp only [run, if_neg (by omega : ¬ (1 + 2 * (k + Q.stages.length) = 0))] at h1
    generalize hr : later v x Q.stages _ _ = r at h1
    obtain ⟨e, y⟩ := r
    cases hop : Q.first.1 <;>
      simp only [hop, close, Prod.mk.injEq, reduceCtorEq, false_and] at h1
    simp only [List.singleton_append, List.cons.injEq] at h1
    obtain ⟨rfl, -, rfl⟩ := h1
    exact out_of_later v x Q.stages _ _ _ (by omega) hr
  have hwin : ∀ (c d : Fin μ) (j : ℕ), j ≤ Q.stages.length →
      window v (j + 1) (receipts μ c (rowOf v Q c)) =
        window v (j + 1) (receipts μ d (rowOf v Q d)) →
      (trail v (Q.stages.take j) [((c : ℕ) : ZMod μ) + 1]).take v =
        (trail v (Q.stages.take j) [((d : ℕ) : ZMod μ) + 1]).take v := by
    intro c d j hj hw
    rw [window_trail v Q.stages _ hj, window_trail v Q.stages _ hj]
    exact congrArg List.reverse hw
  refine ⟨fun c => wrow_length _ _ _, fun c x => ?_, fun c d j hj hw => ?_, fun c d hw x => ?_⟩
  · rw [hz, out_length]
    rfl
  · simp only [rowOf, wrow_getElem?, hwin c d j hj.le hw]
  · rw [hz, hz]
    rcases Nat.eq_zero_or_pos Q.stages.length with h0 | hpos
    · simp [List.length_eq_zero_iff.mp h0, out]
    · obtain ⟨n, hn⟩ : ∃ n, Q.stages.length = n + 1 := ⟨Q.stages.length - 1, by omega⟩
      rw [hn] at hw
      have ht := hwin c d n (by omega) hw
      rw [← List.take_append_drop n Q.stages, out_append, out_append, List.getLast?_append,
        List.getLast?_append, out_congr v x _ ht]
      obtain ⟨y, hy⟩ := out_getLast? v x (Q.stages.drop n)
        (trail v (Q.stages.take n) [((d : ℕ) : ZMod μ) + 1])
        (by simp [List.drop_eq_nil_iff]; omega)
      rw [hy]
      rfl

/-! ## Endpoint packing -/

private theorem scanl_drop {α β : Type*} (f : β → α → β) :
    ∀ (l : List α) (b : β) (n : ℕ), n ≤ l.length →
      (l.scanl f b).drop n = (l.drop n).scanl f ((l.take n).foldl f b)
  | [], _, 0, _ => rfl
  | [], _, n + 1, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | a :: l, b, n + 1, h => by
    simp only [List.scanl_cons, List.drop_succ_cons, List.take_succ_cons, List.foldl_cons]
    exact scanl_drop f l (f b a) n (by simpa using h)

private theorem foldl_bump (row : List Bool) (b : ZMod μ) :
    row.foldl bump b = b + ((row.length + row.count true : ℕ) : ZMod μ) := by
  induction row generalizing b with
  | nil => simp
  | cons a row ih =>
    rw [List.foldl_cons, ih]
    cases a <;> simp [bump] <;> ring

/-- **Endpoint packing.** Rows of a common length `k` with a common final receipt have at most
`2 ^ v` windows at the last stage: a window is fixed by the final receipt and the last
`min v k` widths. -/
private theorem card_le_of_final {k : ℕ} (R : Fin μ → List Bool) (hk : ∀ c, (R c).length = k)
    (he : ∀ c d, (R c).foldl bump (((c : ℕ) : ZMod μ) + 1) =
      (R d).foldl bump (((d : ℕ) : ZMod μ) + 1))
    (hinj : Function.Injective fun c => window v k (receipts μ c (R c))) : μ ≤ 2 ^ v := by
  have hwin : ∀ c, window v k (receipts μ c (R c)) = (((R c).drop (k - v)).scanl bump
      (((R c).take (k - v)).foldl bump (((c : ℕ) : ZMod μ) + 1))).take (k - (k - v)) := by
    intro c
    rw [window, List.drop_take, receipts, scanl_drop _ _ _ _ (by rw [hk]; omega)]
  have hfin : ∀ c, (R c).foldl bump (((c : ℕ) : ZMod μ) + 1) =
      ((R c).take (k - v)).foldl bump (((c : ℕ) : ZMod μ) + 1) +
        ((((R c).drop (k - v)).length + ((R c).drop (k - v)).count true : ℕ) : ZMod μ) := by
    intro c
    conv_lhs => rw [← List.take_append_drop (k - v) (R c)]
    rw [List.foldl_append, foldl_bump]
  let suffix : Fin μ → List.Vector Bool (k - (k - v)) :=
    fun c => ⟨(R c).drop (k - v), by simp [hk]⟩
  have hsuf : Function.Injective suffix := by
    intro c d hcd
    have hs : (R c).drop (k - v) = (R d).drop (k - v) := congrArg Subtype.val hcd
    apply hinj
    have hβ : ((R c).take (k - v)).foldl bump (((c : ℕ) : ZMod μ) + 1) =
        ((R d).take (k - v)).foldl bump (((d : ℕ) : ZMod μ) + 1) := by
      have := he c d
      rw [hfin c, hfin d, hs] at this
      exact add_right_cancel this
    show window v k (receipts μ c (R c)) = window v k (receipts μ d (R d))
    rw [hwin c, hwin d, hs, hβ]
  have := Fintype.card_le_of_injective _ hsuf
  rw [Fintype.card_fin, card_vector, Fintype.card_bool] at this
  calc μ ≤ 2 ^ (k - (k - v)) := this
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The final receipt of a row of `k` stages with `a` doubles from start `c`. -/
private theorem final_receipt {c k a e : ℕ} (row : List Bool) (hl : row.length = k)
    (hc : row.count true = a) (he : c + 1 + (k + a) = e) :
    row.foldl bump (((c : ℕ) : ZMod μ) + 1) = ((e : ℕ) : ZMod μ) := by
  rw [foldl_bump, hl, hc, ← he]
  push_cast
  ring

/-- **Endpoint rows do not identify.** Rows of `μ - 1` stages with `μ - 1 - c` doubles on
start `c` end at one receipt, so below `log₂ μ` receipts two starts share the last window. -/
theorem not_identifies_endpoint (hv : 2 ^ v < μ) (rows : Fin μ → List Bool)
    (h : ∀ c : Fin μ, (rows c).length = μ - 1 ∧ (rows c).count true = μ - 1 - c) :
    ¬ Identifies μ v (μ - 1) rows := by
  intro hid
  have hμ : 2 ≤ μ := by have := Nat.one_le_two_pow (n := v); omega
  have hfin : ∀ c : Fin μ, (rows c).foldl bump (((c : ℕ) : ZMod μ) + 1) =
      (((2 * μ - 1 : ℕ)) : ZMod μ) := fun c =>
    final_receipt (rows c) (h c).1 (h c).2 (by have := c.isLt; omega)
  have := card_le_of_final rows (fun c => (h c).1) (fun c d => by rw [hfin c, hfin d])
    (hid (μ - 1) (by omega) le_rfl)
  omega

/-! ## Full-history targets -/

/-- The start a full-history window names: its oldest receipt `r₀ = c + 1`, less one. -/
private def origin (w : List (ZMod μ)) : ℕ :=
  (w.getLastD 0 - 1).val

/-- Stage `i` of a target given by tables on the stage and the start. -/
private def tableStage (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (i : ℕ) : Stage μ m where
  op := .append
  wide w := wid i (origin w)
  block w x := bit i (origin w) x

/-- The full-history target with `k` later stages that writes `bits (wid i c) (bit i c x)` at
stage `i` from start `c`, after a literal zero. -/
private def table (k : ℕ) (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) : Program μ m where
  first := (.append, .inl false)
  stages := (List.range k).map (tableStage wid bit)

/-- The later word of `table k wid bit` from start `c`. -/
private def word (k : ℕ) (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (c : ℕ) (x : Fin m → Bool) : List Bool :=
  (List.range k).flatMap fun i => bits (wid i c) (bit i c x)

private theorem origin_cons {h : List (ZMod μ)} (hne : h ≠ []) (y : ZMod μ) :
    origin (y :: h) = origin h := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [origin]

private theorem table_later (k : ℕ) (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (x : Fin m → Bool) (c : ℕ) :
    ∀ (n i : ℕ) (h : List (ZMod μ)) (a : ℕ), h ≠ [] → h.length = i + 1 → i + n ≤ k →
      origin h = c → 2 * n ≤ a →
      later k x ((List.range' i n).map (tableStage wid bit)) h a =
        (.completed, (List.range' i n).flatMap fun i => bits (wid i c) (bit i c x))
  | 0, i, h, a, _, _, _, _, _ => by simp [later]
  | n + 1, i, h, a, hne, hlen, hk, ho, ha => by
    rw [List.range'_succ, List.map_cons, List.flatMap_cons]
    simp only [later, tableStage]
    have htake : h.take k = h := List.take_of_length_le (by omega)
    rw [htake, ho]
    have hz := bits_length_le (wid i c) (bit i c x)
    rw [if_neg (by omega)]
    simp only [close]
    rw [table_later k wid bit x c n (i + 1) _ _ (List.cons_ne_nil _ _) (by simp [hlen])
      (by omega) (by rw [origin_cons hne, ho]) (by omega)]

private theorem table_run (k : ℕ) (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (c : Fin μ) (x : Fin m → Bool) (a : ℕ)
    (ha : 1 + 2 * k ≤ a) :
    run (table k wid bit : Program μ m).stages.length (table k wid bit) c x a =
      (.completed, false :: word k wid bit c x) := by
  simp only [run, table, List.length_map, List.length_range, if_neg (by omega : ¬ a = 0)]
  simp only [Sum.elim_inl, id, close, List.range_eq_range']
  rw [table_later k wid bit x c k 0 _ _ (List.cons_ne_nil _ _) rfl (by omega) ?_ (by omega)]
  · simp [word, List.range_eq_range']
  · simp [origin, ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]

private theorem eq_replicate_true {l : List Bool} {n : ℕ} (hl : l.length = n)
    (hc : l.count true = n) : l = List.replicate n true :=
  List.eq_replicate_iff.mpr
    ⟨hl, fun b hb => (List.count_eq_length.mp (hc.trans hl.symm) b hb).symm⟩

private theorem eq_replicate_false {l : List Bool} {n : ℕ} (hl : l.length = n)
    (hc : l.count true = 0) : l = List.replicate n false := by
  refine List.eq_replicate_iff.mpr ⟨hl, fun b hb => ?_⟩
  have := List.count_eq_zero.mp hc
  cases b
  · rfl
  · exact absurd hb this

/-! ## Immediate scope fails -/

/-- **Window one fails** for every modulus and arity. Starts `0` and `1` write a zero and then
zero blocks of widths `22` and `11`; any equivalent keeps these rows, and both starts hold
receipt `3` before the last stage. -/
theorem not_saturates_one (hμ : 2 ≤ μ) : ¬ Saturates μ m 1 := by
  intro hs
  obtain ⟨Q, hQ⟩ := hs (table 2 (fun _ c => decide (c = 0)) fun _ _ _ => (false, false))
  obtain ⟨hlen, htot, hwid, -⟩ := realize hQ (k := 2) (fun c x a ha =>
    table_run 2 (fun _ c => decide (c = 0)) (fun _ _ _ => (false, false)) c x a ha)
  let c0 : Fin μ := ⟨0, by omega⟩
  let c1 : Fin μ := ⟨1, by omega⟩
  have h0 : Q.stages.length + (rowOf 1 Q c0).count true = 4 :=
    (htot c0 fun _ => false).trans (by rfl)
  have h1 : Q.stages.length + (rowOf 1 Q c1).count true = 2 :=
    (htot c1 fun _ => false).trans (by rfl)
  have l0 := List.count_le_length (a := true) (l := rowOf 1 Q c0)
  have l1 := List.count_le_length (a := true) (l := rowOf 1 Q c1)
  rw [hlen] at l0 l1
  have hk : Q.stages.length = 2 := by omega
  have e0 := eq_replicate_true ((hlen c0).trans hk) (by omega)
  have e1 := eq_replicate_false ((hlen c1).trans hk) (by omega)
  have := hwid c0 c1 1 (by omega) (by
    rw [e0, e1]
    simp [window, receipts, bump, c0, c1]
    ring)
  rw [e0, e1] at this
  simp at this

/-! ## The five-start target -/

private theorem four_two {l : List Bool} (hl : l.length = 4) (hc : l.count true = 2) :
    l = [true, true, false, false] ∨ l = [true, false, true, false] ∨
      l = [true, false, false, true] ∨ l = [false, true, true, false] ∨
      l = [false, true, false, true] ∨ l = [false, false, true, true] := by
  match l, hl with
  | [a, b, c, d], _ => cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem natCast_pred (hμ : 1 ≤ μ) : (((μ - 1 : ℕ)) : ZMod μ) = -1 := by
  rw [Nat.cast_sub hμ, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- **Window two fails** for every modulus from five and every arity. Starts `0`, `1`, `2`,
`3` and `μ - 1` write `000000000`, `0000000`, `00000`, `00001` and `000000001`, the others
`00000`; every row of start `1` meets a pair of starts with equal windows of two receipts and
unequal demands. -/
theorem not_saturates_two (hμ : 5 ≤ μ) : ¬ Saturates μ m 2 := by
  intro hs
  let wid : ℕ → ℕ → Bool := fun i c => decide (c = 0 ∨ c = μ - 1 ∨ (c = 1 ∧ i < 2))
  let bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool :=
    fun i c _ => (decide (i = 3 ∧ c = 3), decide (i = 3 ∧ c = μ - 1))
  obtain ⟨Q, hQ⟩ := hs (table 4 wid bit)
  obtain ⟨hlen, htot, hwid, hfin⟩ :=
    realize hQ (k := 4) (fun c x a ha => table_run 4 wid bit c x a ha)
  let c0 : Fin μ := ⟨0, by omega⟩
  let c1 : Fin μ := ⟨1, by omega⟩
  let c2 : Fin μ := ⟨2, by omega⟩
  let c3 : Fin μ := ⟨3, by omega⟩
  let ce : Fin μ := ⟨μ - 1, by omega⟩
  have r4 : List.range 4 = [0, 1, 2, 3] := rfl
  have e0 : (0 : ℕ) ≠ μ - 1 := by omega
  have e1 : (1 : ℕ) ≠ μ - 1 := by omega
  have e2 : (2 : ℕ) ≠ μ - 1 := by omega
  have e3 : (3 : ℕ) ≠ μ - 1 := by omega
  have e3' : μ - 1 ≠ 3 := by omega
  have hc : (((μ - 1 : ℕ)) : ZMod μ) = -1 := natCast_pred (by omega)
  let x₀ : Fin m → Bool := fun _ => false
  have l0 : Q.stages.length + (rowOf 2 Q c0).count true = 8 := by
    rw [htot c0 x₀]; simp [word, r4, wid, bit, bits, c0, e0]
  have l1 : Q.stages.length + (rowOf 2 Q c1).count true = 6 := by
    rw [htot c1 x₀]; simp [word, r4, wid, bit, bits, c1, e1]
  have l2 : Q.stages.length + (rowOf 2 Q c2).count true = 4 := by
    rw [htot c2 x₀]; simp [word, r4, wid, bit, bits, c2, e2]
  have l3 : Q.stages.length + (rowOf 2 Q c3).count true = 4 := by
    rw [htot c3 x₀]; simp [word, r4, wid, bit, bits, c3, e3]
  have le : Q.stages.length + (rowOf 2 Q ce).count true = 8 := by
    rw [htot ce x₀]; simp [word, r4, wid, bit, bits, ce, e3']
  have f1 : (word 4 wid bit c1 x₀).getLast? = some false := by
    simp [word, r4, wid, bit, bits, c1, e1]
  have f3 : (word 4 wid bit c3 x₀).getLast? = some true := by
    simp [word, r4, wid, bit, bits, c3, e3]
  have fe : (word 4 wid bit ce x₀).getLast? = some true := by
    simp [word, r4, wid, bit, bits, ce, e3']
  have k0 := List.count_le_length (a := true) (l := rowOf 2 Q c0)
  rw [hlen] at k0
  have hk : Q.stages.length = 4 := by omega
  have R0 := eq_replicate_true ((hlen c0).trans hk) (by omega)
  have R2 := eq_replicate_false ((hlen c2).trans hk) (by omega)
  have R3 := eq_replicate_false ((hlen c3).trans hk) (by omega)
  have Re := eq_replicate_true ((hlen ce).trans hk) (by omega)
  rw [hk] at hfin hwid
  rcases four_two ((hlen c1).trans hk) (by omega) with R1 | R1 | R1 | R1 | R1 | R1
  · -- 2211: starts 1 and 3 hold (6, 7) before stage 4 and need last bits 0 and 1.
    have := hfin c1 c3 (by rw [R1, R3]; simp [window, receipts, bump, c1, c3]; ring_nf) x₀
    rw [f1, f3] at this
    simp at this
  · -- 2121: starts 1 and 2 hold (4, 5) before stage 3 and need widths 2 and 1.
    have := hwid c1 c2 2 (by omega)
      (by rw [R1, R2]; simp [window, receipts, bump, c1, c2]; ring_nf)
    rw [R1, R2] at this
    simp at this
  · -- 2112: starts 1 and 2 hold (5, 6) before stage 4 and need widths 2 and 1.
    have := hwid c1 c2 3 (by omega)
      (by rw [R1, R2]; simp [window, receipts, bump, c1, c2]; ring_nf)
    rw [R1, R2] at this
    simp at this
  · -- 1221: starts 0 and 1 hold (5, 7) before stage 4 and need widths 2 and 1.
    have := hwid c0 c1 3 (by omega)
      (by rw [R0, R1]; simp [window, receipts, bump, c0, c1]; ring_nf)
    rw [R0, R1] at this
    simp at this
  · -- 1212: starts 0 and 1 hold (3, 5) before stage 3 and need widths 2 and 1.
    have := hwid c0 c1 2 (by omega)
      (by rw [R0, R1]; simp [window, receipts, bump, c0, c1]; ring_nf)
    rw [R0, R1] at this
    simp at this
  · -- 1122: starts 1 and `μ - 1` hold (4, 6) before stage 4 and need last bits 0 and 1.
    have := hfin c1 ce (by rw [R1, Re]; simp [window, receipts, bump, c1, ce, hc]; ring) x₀
    rw [f1, fe] at this
    simp at this

/-! ## Endpoint packing defeats every window below `log₂ μ` -/

private theorem word_succ (k : ℕ) (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (c : ℕ) (x : Fin m → Bool) :
    word (k + 1) wid bit c x = word k wid bit c x ++ bits (wid k c) (bit k c x) := by
  simp [word, List.range_succ]

private theorem word_length_lt (wid : ℕ → ℕ → Bool)
    (bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool) (c a : ℕ) (x : Fin m → Bool)
    (hwid : ∀ i, wid i c = decide (i < a)) : ∀ k, (word k wid bit c x).length = k + min a k
  | 0 => by simp [word]
  | k + 1 => by
    rw [word_succ, List.length_append, word_length_lt wid bit c a x hwid k, bits_length, hwid]
    by_cases hk : k < a <;> simp [hk] <;> omega

/-- **Every window below `log₂ μ` fails** once the arity has `μ` distinct Boolean functions.
Start `c` writes `2 μ - 1 - c` bits ending with its own function of the input, so every row
ends at receipt `2 μ - 1` and the last windows must separate `μ` starts. -/
theorem not_saturates_of_lt (hv : 2 ^ v < μ) (hm : μ ≤ 2 ^ 2 ^ m) : ¬ Saturates μ m v := by
  intro hs
  have hμ : 2 ≤ μ := by have := Nat.one_le_two_pow (n := v); omega
  have hcard : μ ≤ Fintype.card ((Fin m → Bool) → Bool) := by
    simpa [Fintype.card_fun] using hm
  let f : Fin μ ↪ ((Fin m → Bool) → Bool) :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding
  let g : ℕ → (Fin m → Bool) → Bool := fun c => if h : c < μ then f ⟨c, h⟩ else fun _ => false
  let wid : ℕ → ℕ → Bool := fun i c => decide (i + c < μ - 1)
  let bit : ℕ → ℕ → (Fin m → Bool) → Bool × Bool := fun i c x =>
    if i + 2 = μ then (if i + c < μ - 1 then (false, g c x) else (g c x, false))
    else (false, false)
  obtain ⟨Q, hQ⟩ := hs (table (μ - 1) wid bit)
  obtain ⟨hlen, htot, -, hfin⟩ :=
    realize hQ (k := μ - 1) (fun c x a ha => table_run (μ - 1) wid bit c x a ha)
  have hlast : ∀ (c : Fin μ) x, (word (μ - 1) wid bit c x).getLast? = some (f c x) := by
    intro c x
    obtain ⟨n, hn⟩ : ∃ n, μ - 1 = n + 1 := ⟨μ - 2, by omega⟩
    have h2 : n + 2 = μ := by omega
    rw [hn, word_succ, List.getLast?_append]
    by_cases hw : n + c < μ - 1 <;> simp [bits, bit, wid, g, h2, hw, c.isLt]
  have hlength : ∀ (c : Fin μ) x,
      (word (μ - 1) wid bit c x).length = (μ - 1) + (μ - 1 - c) := by
    intro c x
    rw [word_length_lt wid bit c (μ - 1 - c) x (fun i => by
      simp only [wid, decide_eq_decide]; omega)]
    omega
  have hinj :
      Function.Injective fun c => window v Q.stages.length (receipts μ c (rowOf v Q c)) := by
    intro c d hcd
    apply f.injective
    funext x
    have := hfin c d hcd x
    rw [hlast, hlast] at this
    exact Option.some_injective _ this
  have fc : ∀ c : Fin μ,
      (rowOf v Q c).foldl bump (((c : ℕ) : ZMod μ) + 1) = ((2 * μ - 1 : ℕ) : ZMod μ) := by
    intro c
    have := htot c fun _ => false
    rw [hlength] at this
    exact final_receipt _ (hlen c) rfl (by have := c.isLt; omega)
  have := card_le_of_final (rowOf v Q) hlen (fun c d => by rw [fc c, fc d]) hinj
  omega

/-! ## Width-one programs need one receipt -/

/-- The receipts `r, r - 1, ..., r - i`, latest first: the history at stage `i` of a run whose
widths are all one. -/
private def span : ℕ → ZMod μ → List (ZMod μ)
  | 0, r => [r]
  | i + 1, r => r :: span i (r - 1)

/-- The stages from index `i` read through window one: each rebuilds its full history from the
latest receipt and its own index. -/
private def narrowStages (K : ℕ) : ℕ → List (Stage μ m) → List (Stage μ m)
  | _, [] => []
  | i, s :: rest =>
    { op := s.op, wide := fun _ => false,
      block := fun w x => s.block ((span i (w.headD 0)).take K) x } :: narrowStages K (i + 1) rest

private theorem later_narrow (K : ℕ) (x : Fin m → Bool) :
    ∀ (stages : List (Stage μ m)) (i : ℕ) (h : List (ZMod μ)) (a : ℕ),
      (∀ s ∈ stages, ∀ w, s.wide w = false) → h = span i (h.headD 0) →
      later 1 x (narrowStages K i stages) h a = later K x stages h a
  | [], _, _, _, _, _ => rfl
  | s :: rest, i, h, a, hw, hh => by
    have hs : ∀ w, s.wide w = false := hw s List.mem_cons_self
    have h1 : (h.take 1).headD 0 = h.headD 0 := by cases h <;> rfl
    simp only [later, narrowStages, hs, h1, ← hh]
    rw [later_narrow K x rest (i + 1) _ _ (fun s hs => hw s (List.mem_cons_of_mem _ hs))]
    simp only [List.headD_cons, span, bump, Bool.false_eq_true, if_false, add_sub_cancel_right,
      ← hh]

/-- **Width one needs window one**, at every modulus: a program whose width tables are all one
has an equivalent that reads only the latest receipt. -/
theorem unit_window_one (P : Program μ m) (h : ∀ s ∈ P.stages, ∀ w, s.wide w = false) :
    ∃ Q : Program μ m, ∀ c x a, run 1 Q c x a = run P.stages.length P c x a := by
  refine ⟨⟨P.first, narrowStages P.stages.length 0 P.stages⟩, fun c x a => ?_⟩
  simp only [run]
  rw [later_narrow P.stages.length x P.stages 0 _ _ h rfl]

end Minerva.Experiments.ResidueWindow

/-- info: 'Minerva.Experiments.ResidueWindow.run_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.run_cut

/-- info: 'Minerva.Experiments.ResidueWindow.merge_absorbing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.merge_absorbing

/-- info: 'Minerva.Experiments.ResidueWindow.Saturates.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.Saturates.mono

/-- info: 'Minerva.Experiments.ResidueWindow.not_identifies_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.not_identifies_endpoint

/-- info: 'Minerva.Experiments.ResidueWindow.not_saturates_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.not_saturates_one

/-- info: 'Minerva.Experiments.ResidueWindow.not_saturates_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.not_saturates_two

/-- info: 'Minerva.Experiments.ResidueWindow.not_saturates_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.not_saturates_of_lt

/-- info: 'Minerva.Experiments.ResidueWindow.unit_window_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.ResidueWindow.unit_window_one

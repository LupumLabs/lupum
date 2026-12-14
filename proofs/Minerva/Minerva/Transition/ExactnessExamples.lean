import Minerva.Transition.Exactness

set_option autoImplicit false

/-! Named controls for Theorem V and its premises.

The cut pair has equal open and marked languages and passes the checker's receptiveness
rule on each side. H also enables an input at a state with a silent step
(`cut_not_inputsAtCuts`). Under the context that calls `y`, H can stop at state `2` without
a mark, and C cannot: the pair is not exact. H is not `Receptive` for the monitor of C
(`cut_not_receptive`), and no monitor makes both sides `Receptive`
(`cut_no_common_monitor`). The pair is the control for the checker's rule within one side.
It does not show that `InputsAtCuts` is necessary for Theorem V.

The loop pair has a silent step before each input, satisfies every premise, and is exact
by `exact_of_languages`.

The premise controls:
* early-illegal pair: X fails `InputsAtCuts`, both sides are sound, the open languages
  differ on a word outside `Adm`, and the pair is exact by `exact_iff_masked`. Raw language
  equality is not necessary without `InputsAtCuts`.
* early-legal pair: X fails `InputsAtCuts` only, the languages agree, and the pair is exact
  by `exact_iff_masked`. Sufficiency needs no `InputsAtCuts`.
* split pair: X fails `Receptive` and satisfies `InputsAtCuts`, the languages agree, and
  the pair is not exact.
* divergence pair: both sides fail `SilentProgress` only, the pair is exact, and the open
  languages differ.
* empty-alphabet pair: both sides are well formed and the pair is exact, but the marked
  languages differ. Necessity needs a nonempty alphabet.
* switch controls: on the class of the two constant contexts, HiddenSwitch is exact with
  `xyLoop` and LateConstant is not. The open languages of both differ from `xyLoop`. -/

namespace Minerva.Transition.ExactnessExamples

open MinervaOrder.Spine OpenLanguage Exactness

/-- Two input letters. -/
inductive Letter
  | x
  | y
  deriving DecidableEq

/-- H of the cut pair: `0` enables `y` to `1` and moves silently to `2`; `2` enables `x`
to `3`; `1` and `3` are terminal and marked. -/
def cutH : System (Fin 4) Letter Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = some .y ∧ q = 1) ∨ (p = 0 ∧ l = none ∧ q = 2) ∨
    (p = 2 ∧ l = some .x ∧ q = 3)⟩
  input _ := True
  mark p := if p = 1 ∨ p = 3 then some () else none

/-- C of the cut pair: `0` enables `y` to `1` and `x` to `2`; `1` and `2` are terminal and
marked. -/
def cutC : System (Fin 3) Letter Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = some .y ∧ q = 1) ∨ (p = 0 ∧ l = some .x ∧ q = 2)⟩
  input _ := True
  mark p := if p = 0 then none else some ()

theorem cutH_reach {w : List Letter} {p : Fin 4} :
    cutH.Reach 0 w p ↔ (w = [] ∧ (p = 0 ∨ p = 2)) ∨ (w = [.y] ∧ p = 1) ∨ (w = [.x] ∧ p = 3) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | silent _ hs ih =>
      simp only [cutH] at hs
      rcases ih with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | letter _ hs ih =>
      simp only [cutH] at hs
      rcases ih with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .silent .nil (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact .letter (w := []) .nil (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact .letter (w := []) (.silent .nil (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

theorem cutC_reach {w : List Letter} {p : Fin 3} :
    cutC.Reach 0 w p ↔ (w = [] ∧ p = 0) ∨ (w = [.y] ∧ p = 1) ∨ (w = [.x] ∧ p = 2) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | silent _ hs ih =>
      simp only [cutC] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | letter _ hs ih =>
      simp only [cutC] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .letter (w := []) .nil (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact .letter (w := []) .nil (Or.inr ⟨rfl, rfl, rfl⟩)

theorem cutH_terminal {p : Fin 4} : cutH.lts.Terminal p ↔ p = 1 ∨ p = 3 := by
  constructor
  · intro h
    fin_cases p
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (h (some .y) 1)
    · exact Or.inl rfl
    · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (h (some .x) 3)
    · exact Or.inr rfl
  · rintro (rfl | rfl) a q hs <;> simp [cutH] at hs

theorem cutC_terminal {p : Fin 3} : cutC.lts.Terminal p ↔ p = 1 ∨ p = 2 := by
  constructor
  · intro h
    fin_cases p
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (h (some .y) 1)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) a q hs <;> simp [cutC] at hs

/-- The cut pair has equal open languages: `[]`, `[y]`, and `[x]`. -/
theorem cut_open : OpenLanguagesEqual cutH 0 cutC 0 := by
  intro w
  simp only [System.Open, cutH_reach, cutC_reach]
  constructor
  · rintro ⟨p, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨p, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The cut pair has equal marked languages: `[y]` and `[x]`. -/
theorem cut_marked : MarkedLanguagesEqual cutH 0 cutC 0 := by
  intro w m
  simp only [System.Marked, cutH_reach, cutC_reach, cutH_terminal, cutC_terminal]
  constructor
  · rintro ⟨p, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht, -⟩
    · simp at ht
    · simp at ht
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl, rfl⟩
    · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr rfl, rfl⟩
  · rintro ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht, -⟩
    · simp at ht
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl, rfl⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr rfl, rfl⟩

/-- The checker's receptiveness rule: after one word, all quiescent states of one side
enable the same inputs. -/
def CheckerReceptive {S A M : Type} (X : System S A M) (st : S) : Prop :=
  ∀ w p q, X.Reach st w p → X.Reach st w q → X.Quiescent p → X.Quiescent q →
    ∀ a, X.input a → (X.Enables p a ↔ X.Enables q a)

/-- Each side of the cut pair passes the checker's rule: one quiescent state per word. -/
theorem cut_checker : CheckerReceptive cutH 0 ∧ CheckerReceptive cutC 0 := by
  constructor
  · intro w p q hp hq hpq hqq a _
    have h0 : ¬ cutH.Quiescent 0 := fun h => h 2 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rw [cutH_reach] at hp hq
    rcases hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hq with ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · intro w p q hp hq _ _ a _
    rw [cutC_reach] at hp hq
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hq with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all

/-- H enables the input `y` at state `0`, which has a silent step. -/
theorem cut_not_inputsAtCuts : ¬ cutH.InputsAtCuts 0 :=
  fun h => h [] 0 .nil .y trivial ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩ 2
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- The monitor of the cut pair: the letters that C admits after the word. -/
def cutLegal (w : List Letter) (a : Letter) : Prop := cutC.Open 0 (w ++ [a])

/-- The context that calls `y` after every word. -/
def callY : Context cutLegal where
  choose _ := .y
  total w := by
    rintro ⟨a, p, hp⟩
    rw [cutC_reach] at hp
    obtain rfl : w = [] := by
      rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        simpa using congrArg List.length h
    exact ⟨1, cutC_reach.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Under `callY`, H stops at state `2` after the empty word without a mark. -/
theorem cut_stop : FiniteOutcome callY cutH 0 [] none := by
  refine ⟨fun i hi => absurd hi (by simp), 2, cutH_reach.mpr (Or.inl ⟨rfl, Or.inr rfl⟩),
    Or.inr ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩⟩
  · intro q hs
    simp [cutH] at hs
  · rw [cutH_terminal]
    decide
  · intro a ha
    exact absurd trivial ha
  · rintro ⟨-, q, hs⟩
    simp [cutH, callY] at hs

/-- C has no such stop: its only state after the empty word enables `y`. -/
theorem cut_no_stop : ¬ FiniteOutcome callY cutC 0 [] none := by
  rintro ⟨-, p, hp, ⟨ht, -⟩ | ⟨⟨-, -, -, hcall⟩, -⟩⟩ <;>
    obtain (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩) := cutC_reach.mp hp
  · exact absurd (cutC_terminal.mp ht) (by decide)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact hcall ⟨⟨1, cutC_reach.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, 1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The cut pair is not exact, although its languages agree. -/
theorem cut_not_exact : ¬ Exact cutLegal cutH 0 cutC 0 :=
  fun h => cut_no_stop (((h callY).1 [] none).mp cut_stop)

/-- X of the loop pair: `0` moves silently to `1`, and `1` reads the input back to `0`. -/
def loopX : System (Fin 2) Unit Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = none ∧ q = 1) ∨ (p = 1 ∧ l = some () ∧ q = 0)⟩
  input _ := True
  mark _ := none

/-- Y of the loop pair: one state reads the input forever. -/
def loopY : System Unit Unit Unit where
  lts := ⟨fun _ l _ => l = some ()⟩
  input _ := True
  mark _ := none

/-- The monitor of the loop pair: the input is always legal. -/
def loopLegal (_ : List Unit) (_ : Unit) : Prop := True

theorem loopX_reach (w : List Unit) : loopX.Reach 0 w 0 := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w a ih =>
    exact .letter (.silent ih (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inr ⟨rfl, rfl, rfl⟩)

theorem loopY_reach (w : List Unit) : loopY.Reach () w () := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w a ih => exact .letter ih rfl

theorem loopX_wellFormed : loopX.WellFormed loopLegal 0 := by
  have hq : ∀ p : Fin 2, loopX.Quiescent p → p = 1 := by
    intro p hp
    fin_cases p
    · exact absurd (hp 1 (Or.inl ⟨rfl, rfl, rfl⟩)) not_false
    · rfl
  have h1 : loopX.silent.MustComplete 1 :=
    Acc.intro _ fun q ⟨_, hs⟩ => by simp [System.silent, loopX] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w p _ hp x
    obtain rfl := hq p hp
    exact ⟨fun _ => ⟨trivial, 0, Or.inr ⟨rfl, rfl, rfl⟩⟩, fun _ => trivial⟩
  · rintro w p - x - ⟨q, hs⟩ q' hs'
    have hs : (p = 0 ∧ some x = none ∧ q = 1) ∨ (p = 1 ∧ some x = some () ∧ q = 0) := hs
    have hs' : (p = 0 ∧ (none : Option Unit) = none ∧ q' = 1) ∨
        (p = 1 ∧ (none : Option Unit) = some () ∧ q' = 0) := hs'
    rcases hs with ⟨-, h, -⟩ | ⟨rfl, -, -⟩
    · exact absurd h (by simp)
    · rcases hs' with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd h (by decide)
      · exact absurd h (by simp)
  · intro w p _
    fin_cases p
    · exact Acc.intro _ fun q ⟨_, hs⟩ => by
        obtain ⟨-, -, rfl⟩ | ⟨h, -⟩ := hs
        · exact h1
        · exact absurd h (by decide)
    · exact h1
  · intro w p _ l
    exact Set.toFinite _
  · intro w p _ ht
    fin_cases p
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (ht none 1)
    · exact absurd (Or.inr ⟨rfl, rfl, rfl⟩) (ht (some ()) 0)

theorem loopY_wellFormed : loopY.WellFormed loopLegal () := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w p _ _ x
    exact ⟨fun _ => ⟨trivial, (), rfl⟩, fun _ => trivial⟩
  · intro w p _ x _ _ q hs
    simp [loopY] at hs
  · intro w p _
    exact Acc.intro _ fun q ⟨_, hs⟩ => by simp [System.silent, loopY] at hs
  · intro w p _ l
    exact Set.toFinite _
  · intro w p _ ht
    exact absurd rfl (ht (some ()) ())

/-- The loop pair satisfies every premise and has equal languages, so it is exact. -/
theorem loop_exact : Exact loopLegal loopX 0 loopY () :=
  exact_of_languages loopX_wellFormed loopY_wellFormed (fun _ => Iff.rfl)
    (fun w => ⟨fun _ => ⟨(), loopY_reach w⟩, fun _ => ⟨0, loopX_reach w⟩⟩)
    (fun w m => ⟨fun ⟨_, _, _, h⟩ => absurd h (by simp [loopX]),
      fun ⟨_, _, _, h⟩ => absurd h (by simp [loopY])⟩)

/-- H is not `Receptive` for the monitor of C: after the empty word, H reaches the
quiescent state `2`, which refuses the legal input `y`. -/
theorem cut_not_receptive : ¬ cutH.Receptive cutLegal 0 := by
  intro h
  have hq : cutH.Quiescent 2 := fun q hs => by simp [cutH] at hs
  obtain ⟨-, q, hs⟩ := (h [] 2 (cutH_reach.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)) hq .y).mp
    ⟨1, cutC_reach.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  simp [cutH] at hs

/-- No monitor makes both sides of the cut pair `Receptive`: C at its start state needs `y`
legal after the empty word, and H at state `2` needs `y` not legal there. -/
theorem cut_no_common_monitor :
    ∀ legal : List Letter → Letter → Prop,
      ¬ (cutH.Receptive legal 0 ∧ cutC.Receptive legal 0) := by
  rintro legal ⟨hH, hC⟩
  have hq0 : cutC.Quiescent 0 := fun q hs => by simp [cutC] at hs
  have hq2 : cutH.Quiescent 2 := fun q hs => by simp [cutH] at hs
  have hy : legal [] .y := (hC [] 0 .nil hq0 .y).mpr ⟨trivial, 1, Or.inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨-, q, hs⟩ := (hH [] 2 (cutH_reach.mpr (Or.inl ⟨rfl, Or.inr rfl⟩)) hq2 .y).mp hy
  simp [cutH] at hs

/-! ## Premise controls -/

/-- The monitor under which no letter is legal. -/
def noLegal {A : Type} (_ : List A) (_ : A) : Prop := False

/-- The monitor under which every letter is legal after the empty word only. -/
def firstLegal {A : Type} (w : List A) (_ : A) : Prop := w = []

/-- A word in `Adm` under `noLegal` with every letter an input is empty. -/
theorem adm_noLegal {A : Type} {input : A → Prop} (hin : ∀ a, input a) {w : List A}
    (h : Adm input noLegal w) : w = [] := by
  cases w with
  | nil => rfl
  | cons a w => exact False.elim (h 0 (by simp) (hin _))

/-- X of the early-illegal pair: `0` moves silently to `1` and reads the input to `1`; `1`
is terminal and marked. -/
def earlyIllegalX : System (Fin 2) Unit Unit where
  lts := ⟨fun p _ q => p = 0 ∧ q = 1⟩
  input _ := True
  mark p := if p = 1 then some () else none

/-- Y of the early-illegal pair: one terminal and marked state. -/
def earlyIllegalY : System Unit Unit Unit where
  lts := ⟨fun _ _ _ => False⟩
  input _ := True
  mark _ := some ()

/-- X of the early-illegal pair reads the input at state `0`, which has a silent step. -/
theorem earlyIllegal_not_inputsAtCuts : ¬ earlyIllegalX.InputsAtCuts 0 :=
  fun h => h [] 0 .nil () trivial ⟨1, And.intro rfl rfl⟩ 1 (And.intro rfl rfl)

theorem earlyIllegalX_sound : earlyIllegalX.Sound noLegal 0 := by
  have h1 : ∀ l q, ¬ earlyIllegalX.lts.step 1 l q := fun l q hs => by
    simp [earlyIllegalX] at hs
  have m1 : earlyIllegalX.silent.MustComplete 1 :=
    Acc.intro _ fun q ⟨_, hs⟩ => absurd hs (h1 none q)
  refine ⟨?_, ?_, fun w p _ l => Set.toFinite _, ?_⟩
  · intro w p _ hq x
    fin_cases p
    · exact absurd (And.intro rfl rfl) (hq 1)
    · refine iff_of_false not_false ?_
      rintro ⟨-, q, hs⟩
      exact h1 _ q hs
  · intro w p _
    fin_cases p
    · exact Acc.intro _ fun q ⟨_, hs⟩ => by
        obtain ⟨-, rfl⟩ := hs
        exact m1
    · exact m1
  · intro w p _ ht
    fin_cases p
    · exact absurd (And.intro rfl rfl) (ht none 1)
    · rfl

theorem earlyIllegalY_sound : earlyIllegalY.Sound noLegal () := by
  refine ⟨?_, fun w p _ => Acc.intro _ fun q ⟨_, hs⟩ => False.elim hs,
    fun w p _ l => Set.toFinite _, fun w p _ _ => rfl⟩
  intro w p _ _ x
  refine iff_of_false not_false ?_
  rintro ⟨-, q, hs⟩
  exact hs

theorem earlyIllegalY_reach {w : List Unit} {q : Unit} (h : earlyIllegalY.Reach () w q) :
    w = [] := by
  induction h with
  | nil => rfl
  | silent _ hs _ => exact False.elim hs
  | letter _ hs _ => exact False.elim hs

/-- The input word is open on X and not on Y: the raw open languages differ. -/
theorem earlyIllegal_not_open : ¬ OpenLanguagesEqual earlyIllegalX 0 earlyIllegalY () :=
  fun h => by
    obtain ⟨q, hq⟩ := (h [()]).mp ⟨1, .letter (w := []) .nil (And.intro rfl rfl)⟩
    exact absurd (earlyIllegalY_reach hq) (by simp)

/-- The early-illegal pair is exact by `exact_iff_masked`: the only `Adm` word is empty. Raw
language equality is therefore not necessary without `InputsAtCuts`. -/
theorem earlyIllegal_exact : Exact noLegal earlyIllegalX 0 earlyIllegalY () := by
  refine (exact_iff_masked earlyIllegalX_sound earlyIllegalY_sound fun _ => Iff.rfl).mpr
    ⟨fun w hw => ?_, fun w m hw => ?_⟩
  · obtain rfl := adm_noLegal (fun _ => trivial) hw
    exact iff_of_true ⟨0, .nil⟩ ⟨(), .nil⟩
  · obtain rfl := adm_noLegal (fun _ => trivial) hw
    refine iff_of_true ⟨1, .silent .nil (And.intro rfl rfl), fun l q hs => ?_, rfl⟩
      ⟨(), .nil, fun _ _ hs => hs, rfl⟩
    simp [earlyIllegalX] at hs

/-- X of the early-legal pair: `0` moves silently to `1` and reads the input to `2`; `1`
reads the input to `2`; `2` is terminal and marked. -/
def earlyLegalX : System (Fin 3) Unit Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = none ∧ q = 1) ∨ (p = 0 ∧ l = some () ∧ q = 2) ∨
    (p = 1 ∧ l = some () ∧ q = 2)⟩
  input _ := True
  mark p := if p = 2 then some () else none

/-- Y of the early-legal pair: `0` reads the input to `1`; `1` is terminal and marked. -/
def earlyLegalY : System (Fin 2) Unit Unit where
  lts := ⟨fun p l q => p = 0 ∧ l = some () ∧ q = 1⟩
  input _ := True
  mark p := if p = 1 then some () else none

theorem earlyLegalX_reach {w : List Unit} {p : Fin 3} :
    earlyLegalX.Reach 0 w p ↔ (w = [] ∧ (p = 0 ∨ p = 1)) ∨ (w = [()] ∧ p = 2) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | silent _ hs ih =>
      simp only [earlyLegalX] at hs
      rcases ih with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | @letter w a p q _ hs ih =>
      cases a
      simp only [earlyLegalX] at hs
      rcases ih with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .silent .nil (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact .letter (w := []) .nil (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

theorem earlyLegalY_reach {w : List Unit} {p : Fin 2} :
    earlyLegalY.Reach 0 w p ↔ (w = [] ∧ p = 0) ∨ (w = [()] ∧ p = 1) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | silent _ hs ih =>
      simp only [earlyLegalY] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | @letter w a p q _ hs ih =>
      cases a
      simp only [earlyLegalY] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .letter (w := []) .nil ⟨rfl, rfl, rfl⟩

/-- X of the early-legal pair reads the input at state `0`, which has a silent step. -/
theorem earlyLegal_not_inputsAtCuts : ¬ earlyLegalX.InputsAtCuts 0 :=
  fun h => h [] 0 .nil () trivial ⟨2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩ 1
    (Or.inl ⟨rfl, rfl, rfl⟩)

theorem earlyLegalX_sound : earlyLegalX.Sound firstLegal 0 := by
  have m1 : earlyLegalX.silent.MustComplete 1 :=
    Acc.intro _ fun q ⟨_, hs⟩ => by simp [System.silent, earlyLegalX] at hs
  have m2 : earlyLegalX.silent.MustComplete 2 :=
    Acc.intro _ fun q ⟨_, hs⟩ => by simp [System.silent, earlyLegalX] at hs
  refine ⟨?_, ?_, fun w p _ l => Set.toFinite _, ?_⟩
  · intro w p hp hq x
    rcases earlyLegalX_reach.mp hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (hq 1)
    · exact iff_of_true rfl ⟨trivial, 2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · refine iff_of_false (by simp [firstLegal]) ?_
      rintro ⟨-, q, hs⟩
      simp [earlyLegalX] at hs
  · intro w p _
    fin_cases p
    · exact Acc.intro _ fun q ⟨_, hs⟩ => by
        obtain ⟨-, -, rfl⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ := hs
        · exact m1
        · exact absurd h (by simp)
        · exact absurd h (by decide)
    · exact m1
    · exact m2
  · intro w p hp ht
    rcases earlyLegalX_reach.mp hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (ht none 1)
    · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (ht (some ()) 2)
    · rfl

theorem earlyLegalY_sound : earlyLegalY.Sound firstLegal 0 := by
  refine ⟨?_, fun w p _ => Acc.intro _ fun q ⟨_, hs⟩ => by
      simp [System.silent, earlyLegalY] at hs,
    fun w p _ l => Set.toFinite _, ?_⟩
  · intro w p hp _ x
    rcases earlyLegalY_reach.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_true rfl ⟨trivial, 1, rfl, rfl, rfl⟩
    · refine iff_of_false (by simp [firstLegal]) ?_
      rintro ⟨-, q, hs⟩
      simp [earlyLegalY] at hs
  · intro w p hp ht
    rcases earlyLegalY_reach.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, rfl, rfl⟩ (ht (some ()) 1)
    · rfl

theorem earlyLegalX_terminal {p : Fin 3} : earlyLegalX.lts.Terminal p ↔ p = 2 := by
  constructor
  · intro h
    fin_cases p
    · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (h none 1)
    · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (h (some ()) 2)
    · rfl
  · rintro rfl a q hs
    simp [earlyLegalX] at hs

theorem earlyLegalY_terminal {p : Fin 2} : earlyLegalY.lts.Terminal p ↔ p = 1 := by
  constructor
  · intro h
    fin_cases p
    · exact absurd ⟨rfl, rfl, rfl⟩ (h (some ()) 1)
    · rfl
  · rintro rfl a q hs
    simp [earlyLegalY] at hs

/-- The early-legal pair has equal open languages: `[]` and the input word. -/
theorem earlyLegal_open : OpenLanguagesEqual earlyLegalX 0 earlyLegalY 0 := by
  intro w
  simp only [System.Open, earlyLegalX_reach, earlyLegalY_reach]
  constructor
  · rintro ⟨p, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨p, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩

/-- The early-legal pair has equal marked languages: the input word. -/
theorem earlyLegal_marked : MarkedLanguagesEqual earlyLegalX 0 earlyLegalY 0 := by
  intro w m
  simp only [System.Marked, earlyLegalX_reach, earlyLegalY_reach, earlyLegalX_terminal,
    earlyLegalY_terminal]
  constructor
  · rintro ⟨p, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩), ht, -⟩
    · simp at ht
    · simp at ht
    · exact ⟨1, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), ht, -⟩
    · simp at ht
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The early-legal pair fails `InputsAtCuts` on X only, has equal languages, and is exact
by `exact_iff_masked`: sufficiency needs no `InputsAtCuts`. -/
theorem earlyLegal_exact : Exact firstLegal earlyLegalX 0 earlyLegalY 0 :=
  (exact_iff_masked earlyLegalX_sound earlyLegalY_sound fun _ => Iff.rfl).mpr
    ⟨fun w _ => earlyLegal_open w, fun w m _ => earlyLegal_marked w m⟩

/-- X of the split pair: `0` moves silently to `1` and to `2`; `1` reads `x` and `2` reads
`y` to `3`; `3` is terminal and marked. -/
def splitX : System (Fin 4) Letter Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = none ∧ (q = 1 ∨ q = 2)) ∨ (p = 1 ∧ l = some .x ∧ q = 3) ∨
    (p = 2 ∧ l = some .y ∧ q = 3)⟩
  input _ := True
  mark p := if p = 3 then some () else none

/-- Y of the split pair: `0` reads `x` and `y` to `1`; `1` is terminal and marked. -/
def splitY : System (Fin 2) Letter Unit where
  lts := ⟨fun p l q => p = 0 ∧ l ≠ none ∧ q = 1⟩
  input _ := True
  mark p := if p = 1 then some () else none

theorem splitX_reach {w : List Letter} {p : Fin 4} :
    splitX.Reach 0 w p ↔ (w = [] ∧ (p = 0 ∨ p = 1 ∨ p = 2)) ∨ (w = [.x] ∧ p = 3) ∨
      (w = [.y] ∧ p = 3) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | silent _ hs ih =>
      simp only [splitX] at hs
      rcases ih with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | letter _ hs ih =>
      simp only [splitX] at hs
      rcases ih with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .silent .nil (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
    · exact .silent .nil (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)
    · exact .letter (w := []) (.silent .nil (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact .letter (w := []) (.silent .nil (Or.inl ⟨rfl, rfl, Or.inr rfl⟩))
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

theorem splitY_reach {w : List Letter} {p : Fin 2} :
    splitY.Reach 0 w p ↔ (w = [] ∧ p = 0) ∨ (w = [.x] ∧ p = 1) ∨ (w = [.y] ∧ p = 1) := by
  constructor
  · intro h
    induction h with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | silent _ hs ih =>
      simp only [splitY] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    | @letter w a p q _ hs ih =>
      simp only [splitY] at hs
      rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases a <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil
    · exact .letter (w := []) .nil ⟨rfl, by simp, rfl⟩
    · exact .letter (w := []) .nil ⟨rfl, by simp, rfl⟩

/-- X of the split pair is not `Receptive` for `firstLegal`: after the empty word, the
quiescent state `1` refuses the legal input `y`. -/
theorem split_not_receptive : ¬ splitX.Receptive firstLegal 0 := by
  intro h
  have hq : splitX.Quiescent 1 := fun q hs => by simp [splitX] at hs
  obtain ⟨-, q, hs⟩ := (h [] 1 (.silent .nil (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)) hq .y).mp rfl
  simp [splitX] at hs

/-- X of the split pair reads inputs only at quiescent states. -/
theorem split_inputsAtCuts : splitX.InputsAtCuts 0 := by
  rintro w p - a - ⟨q, hs⟩ q' hs'
  simp only [splitX] at hs hs'
  rcases hs with ⟨-, h, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
  · exact absurd h (by simp)
  · simp at hs'
  · simp at hs'

/-- The split pair has equal open languages: `[]`, `[x]` and `[y]`. -/
theorem split_open : OpenLanguagesEqual splitX 0 splitY 0 := by
  intro w
  simp only [System.Open, splitX_reach, splitY_reach]
  constructor
  · rintro ⟨p, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨p, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨3, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The split pair has equal marked languages: `[x]` and `[y]`. -/
theorem split_marked : MarkedLanguagesEqual splitX 0 splitY 0 := by
  intro w m
  constructor
  · rintro ⟨p, hp, ht, -⟩
    rcases splitX_reach.mp hp with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Or.inl ⟨rfl, rfl, Or.inl rfl⟩) (ht none 1)
    · exact absurd (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (ht (some .x) 3)
    · exact absurd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (ht (some .y) 3)
    · exact ⟨1, splitY_reach.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        fun _ _ hs => by simp [splitY] at hs, rfl⟩
    · exact ⟨1, splitY_reach.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        fun _ _ hs => by simp [splitY] at hs, rfl⟩
  · rintro ⟨p, hp, ht, -⟩
    rcases splitY_reach.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨rfl, by simp, rfl⟩ (ht (some .x) 1)
    · exact ⟨3, splitX_reach.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        fun _ _ hs => by simp [splitX] at hs, rfl⟩
    · exact ⟨3, splitX_reach.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        fun _ _ hs => by simp [splitX] at hs, rfl⟩

/-- The context over `firstLegal` that calls `y` after every word. -/
def callFirstY : Context (firstLegal (A := Letter)) where
  choose _ := .y
  total _ := fun ⟨_, h⟩ => h

/-- Under `callFirstY`, X of the split pair stops at state `1` after the empty word without
a mark. -/
theorem split_stop : FiniteOutcome callFirstY splitX 0 [] none := by
  refine ⟨fun i hi => absurd hi (by simp), 1, .silent .nil (Or.inl ⟨rfl, rfl, Or.inl rfl⟩),
    Or.inr ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩⟩
  · intro q hs
    simp [splitX] at hs
  · intro ht
    exact ht (some .x) 3 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · intro a ha
    exact absurd trivial ha
  · rintro ⟨-, q, hs⟩
    simp [splitX, callFirstY] at hs

/-- Y of the split pair has no such stop: its only state after the empty word reads `y`. -/
theorem split_no_stop : ¬ FiniteOutcome callFirstY splitY 0 [] none := by
  rintro ⟨-, p, hp, ⟨ht, -⟩ | ⟨⟨-, -, -, hcall⟩, -⟩⟩ <;>
    obtain (⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩) := splitY_reach.mp hp
  · exact ht (some .x) 1 ⟨rfl, by simp, rfl⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact hcall ⟨rfl, 1, rfl, by simp, rfl⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The split pair satisfies `InputsAtCuts` and has equal languages, but X is not
`Receptive`, and the pair is not exact. -/
theorem split_not_exact : ¬ Exact firstLegal splitX 0 splitY 0 :=
  fun h => split_no_stop (((h callFirstY).1 [] none).mp split_stop)

/-- X of the divergence pair: one state with a silent self-loop. No letter is an input. -/
def divX : System Unit Unit Unit where
  lts := ⟨fun _ l _ => l = none⟩
  input _ := False
  mark _ := none

/-- Y of the divergence pair: `0` emits the output letter to `1`, and `1` has a silent
self-loop. -/
def divY : System (Fin 2) Unit Unit where
  lts := ⟨fun p l q => (p = 0 ∧ l = some () ∧ q = 1) ∨ (p = 1 ∧ l = none ∧ q = 1)⟩
  input _ := False
  mark _ := none

/-- A state with a step to itself is not accessible. -/
theorem not_acc_of_loop {α : Type} {r : α → α → Prop} {a : α} (h : r a a) : ¬ Acc r a := by
  intro hacc
  revert h
  induction hacc with
  | intro x _ ih => exact fun h => ih x h h

theorem divX_reach {w : List Unit} {p : Unit} (h : divX.Reach () w p) : w = [] := by
  induction h with
  | nil => rfl
  | silent _ _ ih => exact ih
  | letter _ hs _ => exact absurd hs (by simp [divX])

theorem divY_reach {w : List Unit} {p : Fin 2} (h : divY.Reach 0 w p) :
    (w = [] ∧ p = 0) ∨ (w = [()] ∧ p = 1) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | silent _ hs ih =>
    simp only [divY] at hs
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  | @letter w a p q _ hs ih =>
    cases a
    simp only [divY] at hs
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

/-- Both sides of the divergence pair fail `SilentProgress`. -/
theorem div_not_progress : ¬ divX.SilentProgress () ∧ ¬ divY.SilentProgress 0 :=
  ⟨fun h => not_acc_of_loop (r := fun t s => divX.silent.Move s t) ⟨(), rfl⟩ (h [] () .nil),
    fun h => not_acc_of_loop (r := fun t s => divY.silent.Move s t)
      ⟨(), Or.inr ⟨rfl, rfl, rfl⟩⟩ (h [()] 1 (.letter (w := []) .nil (Or.inl ⟨rfl, rfl, rfl⟩)))⟩

/-- Both sides of the divergence pair satisfy the other premises of `WellFormed`. -/
theorem div_premises :
    (divX.Receptive noLegal () ∧ divX.InputsAtCuts () ∧ divX.FiniteBranching () ∧
      divX.MarkedTerminals ()) ∧
    (divY.Receptive noLegal 0 ∧ divY.InputsAtCuts 0 ∧ divY.FiniteBranching 0 ∧
      divY.MarkedTerminals 0) := by
  refine ⟨⟨fun w p _ hq => absurd rfl (hq ()), fun _ _ _ _ h => h.elim,
      fun _ _ _ _ => Set.toFinite _, fun _ _ _ ht => absurd rfl (ht none ())⟩,
    ⟨fun w p _ _ x => iff_of_false not_false fun h => h.1, fun _ _ _ _ h => h.elim,
      fun _ _ _ _ => Set.toFinite _, fun w p hp ht => ?_⟩⟩
  rcases divY_reach hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) (ht (some ()) 1)
  · exact absurd (Or.inr ⟨rfl, rfl, rfl⟩) (ht none 1)

/-- The divergence pair is exact: no reached state is terminal or stuck, and no run
retains an infinite word. Its open languages differ: Y emits the output letter. `Open` is
recovered from outcomes only under `SilentProgress`. -/
theorem div_exact : Exact noLegal divX () divY 0 := by
  intro κ
  refine ⟨fun w o => iff_of_false ?_ ?_, fun ω => iff_of_false ?_ ?_⟩
  · rintro ⟨-, p, -, ⟨ht, -⟩ | ⟨⟨hq, -⟩, -⟩⟩
    · exact ht none () rfl
    · exact hq () rfl
  · rintro ⟨-, p, hp, ⟨ht, -⟩ | ⟨⟨hq, -, hobs, -⟩, -⟩⟩ <;>
      rcases divY_reach hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ht (some ()) 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact ht none 1 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact hobs () id ⟨1, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact hq 1 (Or.inr ⟨rfl, rfl, rfl⟩)
  · rintro ⟨hr, -⟩
    obtain ⟨p, hp⟩ := hr.open 1
    have h := congrArg List.length (divX_reach hp)
    simp at h
  · rintro ⟨hr, -⟩
    obtain ⟨p, hp⟩ := hr.open 2
    rcases divY_reach hp with ⟨h, -⟩ | ⟨h, -⟩ <;>
      · have h := congrArg List.length h
        simp at h

theorem div_not_open : ¬ OpenLanguagesEqual divX () divY 0 := fun h => by
  obtain ⟨p, hp⟩ := (h [()]).mpr ⟨1, .letter (w := []) .nil (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  exact absurd (divX_reach hp) (by simp)

/-- X of the empty-alphabet pair: one terminal state marked `true`. -/
def emptyX : System Unit Empty Bool where
  lts := ⟨fun _ _ _ => False⟩
  input _ := True
  mark _ := some true

/-- Y of the empty-alphabet pair: one terminal state marked `false`. -/
def emptyY : System Unit Empty Bool where
  lts := ⟨fun _ _ _ => False⟩
  input _ := True
  mark _ := some false

theorem emptyX_wellFormed : emptyX.WellFormed noLegal () :=
  ⟨fun _ _ _ _ x => x.elim, fun _ _ _ x => x.elim,
    fun _ _ _ => Acc.intro _ fun _ ⟨_, hs⟩ => False.elim hs, fun _ _ _ _ => Set.toFinite _,
    fun _ _ _ _ => rfl⟩

theorem emptyY_wellFormed : emptyY.WellFormed noLegal () :=
  ⟨fun _ _ _ _ x => x.elim, fun _ _ _ x => x.elim,
    fun _ _ _ => Acc.intro _ fun _ ⟨_, hs⟩ => False.elim hs, fun _ _ _ _ => Set.toFinite _,
    fun _ _ _ _ => rfl⟩

/-- Over the empty alphabet no context exists, so `Exact` holds vacuously. -/
theorem empty_exact : Exact noLegal emptyX () emptyY () := fun κ => (κ.choose []).elim

/-- The empty-alphabet pair is well formed and exact, but its marked languages differ.
`languages_of_exact` and `exact_iff_masked` therefore need a nonempty alphabet. -/
theorem empty_not_marked : ¬ MarkedLanguagesEqual emptyX () emptyY () := fun h => by
  obtain ⟨p, -, -, hm⟩ := (h [] true).mp ⟨(), .nil, fun _ _ hs => hs, rfl⟩
  exact absurd hm (by simp [emptyY])

/-! ## A class of two constant contexts -/

/-- Two input letters `x` and `y` and the output letter `b`. -/
inductive Letter3
  | x
  | y
  | b
  deriving DecidableEq

/-- The monitor of the switch controls: `x` and `y` are legal after every word. -/
def xyLegal (_ : List Letter3) (a : Letter3) : Prop := a ≠ .b

/-- The system of a row table over `Letter3`: no silent step, the inputs `x` and `y`, the
output `b`, and no mark. -/
def table {S : Type} (row : S → Letter3 → Option S) : System S Letter3 Unit where
  lts := ⟨fun p l q => match l with
    | none => False
    | some a => row p a = some q⟩
  input a := a ≠ .b
  mark _ := none

/-- A finite table whose states all read `x` and `y` is sound for `xyLegal`. -/
theorem table_sound {S : Type} [Finite S] (row : S → Letter3 → Option S) (st : S)
    (hen : ∀ p a, a ≠ .b → (row p a).isSome) : (table row).Sound xyLegal st := by
  have en : ∀ p a, a ≠ .b → (table row).Enables p a := fun p a ha =>
    Option.isSome_iff_exists.mp (hen p a ha)
  refine ⟨fun w p _ _ a => ⟨fun ha => ⟨ha, en p a ha⟩, fun h => h.1⟩,
    fun w p _ => Acc.intro _ fun q ⟨_, hs⟩ => False.elim hs, fun w p _ l => Set.toFinite _,
    fun w p _ ht => ?_⟩
  obtain ⟨q, hq⟩ := en p .x (by decide)
  exact absurd hq (ht _ q)

/-- Let `P` hold at `st`, and let every `b` or `c` step from a state in `P` read `c` and
stay in `P`. Then a reached word of `b` and `c` letters has `c` letters only and ends in
`P`. -/
theorem table_closed {S : Type} {row : S → Letter3 → Option S} {st : S} (P : S → Prop)
    {c : Letter3} (h0 : P st)
    (hstep : ∀ p a q, P p → row p a = some q → (a = .b ∨ a = c) → a = c ∧ P q)
    {w : List Letter3} {p : S} (h : (table row).Reach st w p)
    (hw : ∀ a ∈ w, a = .b ∨ a = c) : P p ∧ ∀ a ∈ w, a = c := by
  revert hw
  induction h with
  | nil => exact fun _ => ⟨h0, by simp⟩
  | silent _ hs _ => exact False.elim hs
  | @letter v a p q _ hs ih =>
    intro hw
    obtain ⟨hp, hv⟩ := ih fun a' ha' => hw a' (List.mem_append_left _ ha')
    obtain ⟨rfl, hq⟩ := hstep p a q hp hs (hw a (by simp))
    exact ⟨hq, fun a' ha' => (List.mem_append.mp ha').elim (hv a') List.mem_singleton.mp⟩

/-- Let `P` hold at `st`, and let each state in `P` have a `c` step into `P`. Then the
table admits every word of `c` letters. -/
theorem table_open_of_closed {S : Type} {row : S → Letter3 → Option S} {st : S}
    (P : S → Prop) {c : Letter3} (h0 : P st) (hnext : ∀ p, P p → ∃ q, P q ∧ row p c = some q)
    (w : List Letter3) (hw : ∀ a ∈ w, a = c) : ∃ p, P p ∧ (table row).Reach st w p := by
  revert hw
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨st, h0, .nil⟩
  | append_singleton v a ih =>
    intro hw
    obtain ⟨p, hp, hr⟩ := ih fun a' ha' => hw a' (List.mem_append_left _ ha')
    obtain rfl := hw a (by simp)
    obtain ⟨q, hq, hs⟩ := hnext p hp
    exact ⟨q, hq, .letter hr hs⟩

/-- Y of the switch controls: one state that reads `x` and `y` forever. -/
def xyLoop : System Unit Letter3 Unit := table fun _ a => if a = .b then none else some ()

theorem xyLoop_open {w : List Letter3} : xyLoop.Open () w ↔ ∀ a ∈ w, a ≠ .b := by
  constructor
  · rintro ⟨p, hp⟩
    induction hp with
    | nil => simp
    | silent _ hs _ => exact False.elim hs
    | @letter v a p q _ hs ih =>
      have ha : a ≠ .b := by
        rintro rfl
        simp [xyLoop, table] at hs
      intro a' ha'
      rcases List.mem_append.mp ha' with h | h
      · exact ih a' h
      · rw [List.mem_singleton.mp h]
        exact ha
  · intro hw
    induction w using List.reverseRecOn with
    | nil => exact ⟨(), .nil⟩
    | append_singleton v a ih =>
      obtain ⟨p, hp⟩ := ih fun a' ha' => hw a' (List.mem_append_left _ ha')
      have ha : a ≠ .b := hw a (by simp)
      exact ⟨(), .letter hp (show (if a = .b then none else some ()) = some () by simp [ha])⟩

theorem xyLoop_sound : xyLoop.Sound xyLegal () :=
  table_sound _ () fun p a => by cases a <;> revert p <;> decide

/-- The context that calls the input `c` after every word. -/
def callConst (c : Letter3) (hc : c ≠ .b) : Context xyLegal where
  choose _ := c
  total _ _ := hc

/-- The class of the two constant contexts: always `x`, and always `y`. -/
def constants : Set (Context xyLegal) := {callConst .x (by decide), callConst .y (by decide)}

/-- Under a constant context that calls `c`, each letter of a compatible word is `b` or
`c`. -/
theorem letters_of_compatible {κ : Context xyLegal} {c : Letter3} (hκ : ∀ v, κ.choose v = c)
    {w : List Letter3} (h : Compatible (fun a => a ≠ .b) κ w) : ∀ a ∈ w, a = .b ∨ a = c := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  by_cases hb : w[i] = .b
  · exact Or.inl hb
  · exact Or.inr ((h i hi hb).1.trans (hκ _))

/-- A word of `b` and `c` letters is compatible with a constant context that calls `c`. -/
theorem compatible_of_letters {κ : Context xyLegal} {c : Letter3} (hκ : ∀ v, κ.choose v = c)
    (hcb : c ≠ .b) {w : List Letter3} (hw : ∀ a ∈ w, a = .b ∨ a = c) :
    Compatible (fun a => a ≠ .b) κ w := by
  intro i hi ha
  rcases hw _ (List.getElem_mem hi) with hb | hc
  · exact absurd hb ha
  · refine ⟨hc.trans (hκ _).symm, ?_⟩
    show w[i] ≠ .b
    rw [hc]
    exact hcb

/-- Under the premises of `table_closed` and `table_open_of_closed`, the table and
`xyLoop` agree on each word of `b` and `c` letters. -/
theorem table_open_iff {S : Type} {row : S → Letter3 → Option S} {st : S} (P : S → Prop)
    {c : Letter3} (hcb : c ≠ .b) (h0 : P st)
    (hstep : ∀ p a q, P p → row p a = some q → (a = .b ∨ a = c) → a = c ∧ P q)
    (hnext : ∀ p, P p → ∃ q, P q ∧ row p c = some q)
    {w : List Letter3} (hw : ∀ a ∈ w, a = .b ∨ a = c) :
    (table row).Open st w ↔ xyLoop.Open () w := by
  rw [xyLoop_open]
  constructor
  · rintro ⟨p, hp⟩ a ha
    rw [(table_closed P h0 hstep hp hw).2 a ha]
    exact hcb
  · intro hy
    obtain ⟨p, -, hp⟩ := table_open_of_closed P h0 hnext w fun a ha =>
      (hw a ha).resolve_left (hy a ha)
    exact ⟨p, hp⟩

/-- The rows of `hiddenSwitch`: `x` moves `0` to `1`, `y` moves `1` to `2`, `b` moves `2`
and `3` to `3`, and every other input row keeps the state. -/
def hiddenRow (p : Fin 4) : Letter3 → Option (Fin 4)
  | .x => some (if p = 0 then 1 else p)
  | .y => some (if p = 1 then 2 else p)
  | .b => if 2 ≤ p then some 3 else none

/-- HiddenSwitch: `b` is enabled only after an `x` that a `y` follows. -/
def hiddenSwitch : System (Fin 4) Letter3 Unit := table hiddenRow

/-- The rows of `lateConstant`: `x` moves `p` to `p + 1` up to `3`, `y` moves every state
to `0`, and `b` reads at `3` only. -/
def lateRow (p : Fin 4) : Letter3 → Option (Fin 4)
  | .x => some (if p = 3 then 3 else p + 1)
  | .y => some 0
  | .b => if p = 3 then some 3 else none

/-- LateConstant: `b` is enabled after three `x` in a row. -/
def lateConstant : System (Fin 4) Letter3 Unit := table lateRow

theorem hiddenSwitch_sound : hiddenSwitch.Sound xyLegal 0 :=
  table_sound _ 0 fun p a => by cases a <;> revert p <;> decide

theorem lateConstant_sound : lateConstant.Sound xyLegal 0 :=
  table_sound _ 0 fun p a => by cases a <;> revert p <;> decide

/-- HiddenSwitch and `xyLoop` are exact on the class of the two constant contexts. -/
theorem hidden_exactOn : ExactOn constants hiddenSwitch 0 xyLoop () := by
  refine (exact_on_iff hiddenSwitch_sound xyLoop_sound fun _ => Iff.rfl).mpr
    ⟨fun w hw => ?_, fun w m _ => iff_of_false ?_ ?_⟩
  · obtain ⟨κ, hκ, hc⟩ := hw
    simp only [constants, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    rcases hκ with rfl | rfl
    · exact table_open_iff (· ≤ 1) (c := .x) (by decide) (by decide)
        (fun p a q => by cases a <;> revert p q <;> decide) (by decide)
        (letters_of_compatible (fun _ => rfl) hc)
    · exact table_open_iff (· = 0) (c := .y) (by decide) rfl
        (fun p a q => by cases a <;> revert p q <;> decide) (by decide)
        (letters_of_compatible (fun _ => rfl) hc)
  · rintro ⟨p, -, -, hm⟩
    exact absurd hm (by simp [hiddenSwitch, table])
  · rintro ⟨p, -, -, hm⟩
    exact absurd hm (by simp [xyLoop, table])

theorem hidden_reach : hiddenSwitch.Reach 0 [.x, .y, .b] 3 := by
  have h1 : hiddenSwitch.Reach 0 [.x] 1 :=
    .letter (w := []) .nil (show hiddenRow 0 .x = some 1 by decide)
  have h2 : hiddenSwitch.Reach 0 [.x, .y] 2 := .letter h1 (show hiddenRow 1 .y = some 2 by decide)
  exact .letter h2 (show hiddenRow 2 .b = some 3 by decide)

/-- HiddenSwitch admits `[x, y, b]` and `xyLoop` does not: the open languages differ. -/
theorem hidden_not_open : ¬ OpenLanguagesEqual hiddenSwitch 0 xyLoop () := fun h =>
  xyLoop_open.mp ((h _).mp ⟨3, hidden_reach⟩) .b (by simp) rfl

theorem late_reach : lateConstant.Reach 0 [.x, .x, .x, .b] 3 := by
  have h1 : lateConstant.Reach 0 [.x] 1 :=
    .letter (w := []) .nil (show lateRow 0 .x = some 1 by decide)
  have h2 : lateConstant.Reach 0 [.x, .x] 2 := .letter h1 (show lateRow 1 .x = some 2 by decide)
  have h3 : lateConstant.Reach 0 [.x, .x, .x] 3 :=
    .letter h2 (show lateRow 2 .x = some 3 by decide)
  exact .letter h3 (show lateRow 3 .b = some 3 by decide)

/-- LateConstant admits `[x, x, x, b]` and `xyLoop` does not: the open languages differ. -/
theorem late_not_open : ¬ OpenLanguagesEqual lateConstant 0 xyLoop () := fun h =>
  xyLoop_open.mp ((h _).mp ⟨3, late_reach⟩) .b (by simp) rfl

/-- LateConstant and `xyLoop` are not exact on the class of the two constant contexts: the
word `[x, x, x, b]` is compatible with the context that always calls `x`. -/
theorem late_not_exactOn : ¬ ExactOn constants lateConstant 0 xyLoop () := by
  intro h
  have ho := ((exact_on_iff lateConstant_sound xyLoop_sound fun _ => Iff.rfl).mp h).1
  have hc : Compatibles lateConstant.input constants [.x, .x, .x, .b] :=
    ⟨_, Set.mem_insert _ _, compatible_of_letters (c := .x) (fun _ => rfl) (by decide)
      (by decide)⟩
  exact xyLoop_open.mp ((ho _ hc).mp ⟨3, late_reach⟩) .b (by simp) rfl

end Minerva.Transition.ExactnessExamples

/-- info: 'Minerva.Transition.ExactnessExamples.Letter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.Letter

/-- info: 'Minerva.Transition.ExactnessExamples.cutH' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutH

/-- info: 'Minerva.Transition.ExactnessExamples.cutC' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutC

/-- info: 'Minerva.Transition.ExactnessExamples.cutH_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutH_reach

/-- info: 'Minerva.Transition.ExactnessExamples.cutC_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutC_reach

/-- info: 'Minerva.Transition.ExactnessExamples.cutH_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutH_terminal

/-- info: 'Minerva.Transition.ExactnessExamples.cutC_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutC_terminal

/-- info: 'Minerva.Transition.ExactnessExamples.cut_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_open

/-- info: 'Minerva.Transition.ExactnessExamples.cut_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_marked

/-- info: 'Minerva.Transition.ExactnessExamples.CheckerReceptive' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.CheckerReceptive

/-- info: 'Minerva.Transition.ExactnessExamples.cut_checker' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_checker

/-- info: 'Minerva.Transition.ExactnessExamples.cut_not_inputsAtCuts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_not_inputsAtCuts

/-- info: 'Minerva.Transition.ExactnessExamples.cutLegal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cutLegal

/-- info: 'Minerva.Transition.ExactnessExamples.callY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.callY

/-- info: 'Minerva.Transition.ExactnessExamples.cut_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_stop

/-- info: 'Minerva.Transition.ExactnessExamples.cut_no_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_no_stop

/-- info: 'Minerva.Transition.ExactnessExamples.cut_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_not_exact

/-- info: 'Minerva.Transition.ExactnessExamples.loopX' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopX

/-- info: 'Minerva.Transition.ExactnessExamples.loopY' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopY

/-- info: 'Minerva.Transition.ExactnessExamples.loopLegal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopLegal

/-- info: 'Minerva.Transition.ExactnessExamples.loopX_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopX_reach

/-- info: 'Minerva.Transition.ExactnessExamples.loopY_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopY_reach

/-- info: 'Minerva.Transition.ExactnessExamples.loopX_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopX_wellFormed

/-- info: 'Minerva.Transition.ExactnessExamples.loopY_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loopY_wellFormed

/-- info: 'Minerva.Transition.ExactnessExamples.loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.loop_exact

/-- info: 'Minerva.Transition.ExactnessExamples.cut_not_receptive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_not_receptive

/-- info: 'Minerva.Transition.ExactnessExamples.cut_no_common_monitor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.cut_no_common_monitor

/-- info: 'Minerva.Transition.ExactnessExamples.noLegal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.noLegal

/-- info: 'Minerva.Transition.ExactnessExamples.firstLegal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.firstLegal

/-- info: 'Minerva.Transition.ExactnessExamples.adm_noLegal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.adm_noLegal

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegalX' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegalX

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegalY' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegalY

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegal_not_inputsAtCuts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegal_not_inputsAtCuts

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegalX_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegalX_sound

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegalY_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegalY_sound

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegalY_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegalY_reach

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegal_not_open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegal_not_open

/-- info: 'Minerva.Transition.ExactnessExamples.earlyIllegal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyIllegal_exact

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalX' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalX

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalY' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalY

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalX_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalX_reach

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalY_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalY_reach

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegal_not_inputsAtCuts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegal_not_inputsAtCuts

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalX_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalX_sound

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalY_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalY_sound

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalX_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalX_terminal

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegalY_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegalY_terminal

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegal_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegal_open

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegal_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegal_marked

/-- info: 'Minerva.Transition.ExactnessExamples.earlyLegal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.earlyLegal_exact

/-- info: 'Minerva.Transition.ExactnessExamples.splitX' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.splitX

/-- info: 'Minerva.Transition.ExactnessExamples.splitY' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.splitY

/-- info: 'Minerva.Transition.ExactnessExamples.splitX_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.splitX_reach

/-- info: 'Minerva.Transition.ExactnessExamples.splitY_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.splitY_reach

/-- info: 'Minerva.Transition.ExactnessExamples.split_not_receptive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_not_receptive

/-- info: 'Minerva.Transition.ExactnessExamples.split_inputsAtCuts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_inputsAtCuts

/-- info: 'Minerva.Transition.ExactnessExamples.split_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_open

/-- info: 'Minerva.Transition.ExactnessExamples.split_marked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_marked

/-- info: 'Minerva.Transition.ExactnessExamples.callFirstY' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.callFirstY

/-- info: 'Minerva.Transition.ExactnessExamples.split_stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_stop

/-- info: 'Minerva.Transition.ExactnessExamples.split_no_stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_no_stop

/-- info: 'Minerva.Transition.ExactnessExamples.split_not_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.split_not_exact

/-- info: 'Minerva.Transition.ExactnessExamples.divX' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.divX

/-- info: 'Minerva.Transition.ExactnessExamples.divY' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.divY

/-- info: 'Minerva.Transition.ExactnessExamples.not_acc_of_loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.not_acc_of_loop

/-- info: 'Minerva.Transition.ExactnessExamples.divX_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.divX_reach

/-- info: 'Minerva.Transition.ExactnessExamples.divY_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.divY_reach

/-- info: 'Minerva.Transition.ExactnessExamples.div_not_progress' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.div_not_progress

/-- info: 'Minerva.Transition.ExactnessExamples.div_premises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.div_premises

/-- info: 'Minerva.Transition.ExactnessExamples.div_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.div_exact

/-- info: 'Minerva.Transition.ExactnessExamples.div_not_open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.div_not_open

/-- info: 'Minerva.Transition.ExactnessExamples.emptyX' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.emptyX

/-- info: 'Minerva.Transition.ExactnessExamples.emptyY' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.emptyY

/-- info: 'Minerva.Transition.ExactnessExamples.emptyX_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.emptyX_wellFormed

/-- info: 'Minerva.Transition.ExactnessExamples.emptyY_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.emptyY_wellFormed

/-- info: 'Minerva.Transition.ExactnessExamples.empty_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.empty_exact

/-- info: 'Minerva.Transition.ExactnessExamples.empty_not_marked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.empty_not_marked

/-- info: 'Minerva.Transition.ExactnessExamples.Letter3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.Letter3

/-- info: 'Minerva.Transition.ExactnessExamples.xyLegal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.xyLegal

/-- info: 'Minerva.Transition.ExactnessExamples.table' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.table

/-- info: 'Minerva.Transition.ExactnessExamples.table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.table_sound

/-- info: 'Minerva.Transition.ExactnessExamples.table_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.table_closed

/-- info: 'Minerva.Transition.ExactnessExamples.table_open_of_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.table_open_of_closed

/-- info: 'Minerva.Transition.ExactnessExamples.xyLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.xyLoop

/-- info: 'Minerva.Transition.ExactnessExamples.xyLoop_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.xyLoop_open

/-- info: 'Minerva.Transition.ExactnessExamples.xyLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.xyLoop_sound

/-- info: 'Minerva.Transition.ExactnessExamples.callConst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.callConst

/-- info: 'Minerva.Transition.ExactnessExamples.constants' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.constants

/-- info: 'Minerva.Transition.ExactnessExamples.letters_of_compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.letters_of_compatible

/-- info: 'Minerva.Transition.ExactnessExamples.compatible_of_letters' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.compatible_of_letters

/-- info: 'Minerva.Transition.ExactnessExamples.table_open_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.table_open_iff

/-- info: 'Minerva.Transition.ExactnessExamples.hiddenRow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hiddenRow

/-- info: 'Minerva.Transition.ExactnessExamples.hiddenSwitch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hiddenSwitch

/-- info: 'Minerva.Transition.ExactnessExamples.lateRow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.lateRow

/-- info: 'Minerva.Transition.ExactnessExamples.lateConstant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.lateConstant

/-- info: 'Minerva.Transition.ExactnessExamples.hiddenSwitch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hiddenSwitch_sound

/-- info: 'Minerva.Transition.ExactnessExamples.lateConstant_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.lateConstant_sound

/-- info: 'Minerva.Transition.ExactnessExamples.hidden_exactOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hidden_exactOn

/-- info: 'Minerva.Transition.ExactnessExamples.hidden_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hidden_reach

/-- info: 'Minerva.Transition.ExactnessExamples.hidden_not_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.hidden_not_open

/-- info: 'Minerva.Transition.ExactnessExamples.late_reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.late_reach

/-- info: 'Minerva.Transition.ExactnessExamples.late_not_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.late_not_open

/-- info: 'Minerva.Transition.ExactnessExamples.late_not_exactOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ExactnessExamples.late_not_exactOn

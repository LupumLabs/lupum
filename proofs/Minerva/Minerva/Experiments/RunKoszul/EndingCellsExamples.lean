import Minerva.Experiments.RunKoszul.InverseEndings

/-!
# A repeated final label under the partial inverse cube law

The layered example has two ending cells with event `a` and final
transition `2 --a→ 3`. The five declared flips connect their completed runs,
although their head runs `bc` and `cb` lie in distinct classes from layer zero.
Restoring the single declaration `bc` at layer zero identifies the two heads
with the same transition table.

The two-state example exhibits the same collision even with partial injective
event maps. Both head classes there are nonidentity loops.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.Examples

inductive Layer where
  | zero | one | two | three
  deriving DecidableEq

inductive Event where
  | a | b | c
  deriving DecidableEq

open Layer Event

private def advance : Layer → Event → Option Layer
  | zero, _ => some one
  | one, _ => some two
  | two, _ => some three
  | three, _ => none

/-- `restore` declares the missing square at layer zero. -/
def layered (restore : Bool) : Automaton Layer Event where
  step := advance
  declared r x y := x ≠ y ∧ (r = one ∨ r = zero ∧ (restore = true ∨ x = a ∨ y = a))
  symmetric := by
    intro r x y h
    exact ⟨Ne.symm h.1,
      by simpa only [or_comm (a := x = a) (b := y = a)] using h.2⟩
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    rintro r x y ⟨_, rfl | ⟨rfl, _⟩⟩
    · exact ⟨three, rfl, rfl⟩
    · exact ⟨two, rfl, rfl⟩

/-- The inverse implication with premise event `a` holds at every layer. -/
theorem inverse_at_a (r : Layer) (x y : Event) :
    UpperHalf (layered false) r x a y → LowerHalf (layered false) r x a y := by
  cases r <;> cases x <;> cases y <;>
    simp [UpperHalf, LowerHalf, layered, advance]

/-- The same automaton fails the full inverse law at layer zero with premise event `b`. -/
theorem inverse_fails_at_b :
    UpperHalf (layered false) zero a b c ∧ ¬ LowerHalf (layered false) zero a b c := by
  simp [UpperHalf, LowerHalf, layered, advance]

private def bc (restore : Bool) : Run (layered restore) zero := ⟨[b, c], two, rfl⟩
private def cb (restore : Bool) : Run (layered restore) zero := ⟨[c, b], two, rfl⟩
private def bca (restore : Bool) : Run (layered restore) zero := (bc restore).snoc a three rfl
private def cba (restore : Bool) : Run (layered restore) zero := (cb restore).snoc a three rfl

/-- The five flips go around the potentially undeclared `bc` square at the initial state. -/
private theorem five_flips {State : Type} {A : Automaton State Event} {source target : State}
    {first last : Run A source} (firstWord : first.word = [b, c, a]) (lastWord : last.word = [c, b, a])
    (executes : ∀ x y z : Event, x ≠ y → x ≠ z → y ≠ z → A.execute source [x, y, z] = some target)
    (lower : LowerHalf A source b a c)
    (afterB : ∃ next, A.execute source [b] = some next ∧ A.declared next c a)
    (afterC : ∃ next, A.execute source [c] = some next ∧ A.declared next a b) :
    Flips A source first last := by
  obtain ⟨ba, ac, nextA, stepA, bcAtA⟩ := lower
  obtain ⟨nextB, ranB, caAtB⟩ := afterB
  obtain ⟨nextC, ranC, abAtC⟩ := afterC
  let bac : Run A source := ⟨[b, a, c], target, executes b a c (by decide) (by decide) (by decide)⟩
  let abc : Run A source := ⟨[a, b, c], target, executes a b c (by decide) (by decide) (by decide)⟩
  let acb : Run A source := ⟨[a, c, b], target, executes a c b (by decide) (by decide) (by decide)⟩
  let cab : Run A source := ⟨[c, a, b], target, executes c a b (by decide) (by decide) (by decide)⟩
  have h₁ : Flip A source first bac :=
    .swap ⟨[b], nextB, ranB⟩ c a [] caAtB firstWord rfl
  have h₂ : Flip A source bac abc := .swap (Run.empty A source) b a [c] ba rfl rfl
  have h₃ : Flip A source abc acb :=
    .swap ⟨[a], nextA, by simp [Automaton.execute, stepA]⟩ b c [] bcAtA rfl rfl
  have h₄ : Flip A source acb cab := .swap (Run.empty A source) a c [b] ac rfl rfl
  have h₅ : Flip A source cab last :=
    .swap ⟨[c], nextC, ranC⟩ a b [] abAtC rfl lastWord
  exact .tail (.tail (.tail (.tail (.single h₁) h₂) h₃) h₄) h₅

private theorem no_flip_from_bc {State : Type} {A : Automaton State Event} {source : State}
    {first last : Run A source} (word : first.word = [b, c]) (missing : ¬ A.declared source b c)
    (h : Flip A source first last) : False := by
  cases h with
  | swap head x y tail declared leftWord _ =>
      have hlen := congrArg List.length leftWord
      simp only [word, List.length_cons, List.length_nil, List.length_append] at hlen
      have hword : head.word = [] := List.length_eq_zero_iff.mp (by omega)
      have htarget : head.target = source := by
        have hex := head.executed
        rw [hword] at hex
        exact (Option.some.inj hex).symm
      simp only [word, hword, List.nil_append, List.cons.injEq] at leftWord
      rcases leftWord with ⟨rfl, rfl, _⟩
      exact missing (htarget ▸ declared)

private theorem head_classes_distinct {State : Type} {A : Automaton State Event} {source : State}
    {first last : Run A source} (firstWord : first.word = [b, c]) (lastWord : last.word = [c, b])
    (missing : ¬ A.declared source b c) : RunClass.ofRun first ≠ RunClass.ofRun last := by
  intro heq
  have isolated (r : Run A source) (h : Flips A source first r) : r = first := by
    induction h with
    | refl => rfl
    | tail _ step ih => exact (no_flip_from_bc firstWord missing (ih ▸ step)).elim
  have words := congrArg Run.word (isolated _ (RunClass.eq_iff_flips.mp heq))
  rw [lastWord, firstWord] at words
  simp at words

private theorem bca_flips_cba : Flips (layered false) zero (bca false) (cba false) :=
  five_flips rfl rfl (target := three) (fun _ _ _ _ _ _ => rfl)
    (by simp [LowerHalf, layered, advance]) ⟨one, rfl, by simp [layered]⟩
    ⟨one, rfl, by simp [layered]⟩

/-- The class of `bca` in the automaton with the undeclared square. -/
def collisionClass : RunClass (layered false) zero := RunClass.ofRun (bca false)

private def endingBC : EndingCell collisionClass :=
  ⟨RunClass.ofRun (bc false), a, ⟨bc false, three, rfl, rfl, rfl⟩⟩

private def endingCB : EndingCell collisionClass :=
  ⟨RunClass.ofRun (cb false), a,
    ⟨cb false, three, rfl, rfl, RunClass.eq_iff_flips.mpr bca_flips_cba |>.symm⟩⟩

/-- A class has two `a`-endings with distinct heads from zero and the same actual last edge. -/
theorem same_transition_distinct_heads :
    ∃ left right : EndingCell collisionClass,
      left.head ≠ right.head ∧ left.event = a ∧ right.event = a ∧
      left.head.target = two ∧ right.head.target = two ∧
      collisionClass.target = three ∧ (layered false).step two a = some three :=
  ⟨endingBC, endingCB, head_classes_distinct rfl rfl (by simp [layered]),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem perm_pair {x y : Event} {word : List Event} (p : word.Perm [x, y]) :
    word = [x, y] ∨ word = [y, x] := by
  obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp (p.mem_iff.mpr (by simp : x ∈ [x, y]))
  have eq : pre ++ post = [y] := ((List.perm_middle.symm.trans p).cons_inv).eq_singleton
  rcases List.append_eq_singleton_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem unique_over_square {x y event : Event} (square : (layered false).declared zero x y)
    (order : [b, c, a].Perm ([x, y] ++ [event]))
    (left right : EndingCell collisionClass) (hl : left.event = event) (hr : right.event = event) :
    left = right := by
  let representative : Run (layered false) zero := ⟨[x, y], two, rfl⟩
  have head_eq (cell : EndingCell collisionClass) (label : cell.event = event) :
      cell.head = RunClass.ofRun representative := by
    obtain ⟨run, target, step, hhead, htotal⟩ := cell.snoc
    have perm := (flips_perm (RunClass.eq_iff_flips.mp htotal)).trans order
    change (run.word ++ [cell.event]).Perm ([x, y] ++ [event]) at perm
    rw [label] at perm
    rcases perm_pair ((List.perm_append_right_iff [event]).mp perm) with word | word
    · exact hhead.symm.trans (congrArg RunClass.ofRun (Run.eq_of_word word))
    · exact hhead.symm.trans (RunClass.eq_iff_flips.mpr <| .single <|
        .swap (Run.empty _ _) y x [] ((layered false).symmetric square) word rfl)
  exact EndingCell.ext ((head_eq left hl).trans (head_eq right hr).symm) (hl.trans hr.symm)

/-- In this component, each other label determines at most one ending cell. -/
theorem good_endings_unique (left right : EndingCell collisionClass)
    (same : left.event = right.event) (good : left.event ≠ a) : left = right := by
  cases h : left.event with
  | a => exact (good h).elim
  | b =>
    exact unique_over_square (x := c) (y := a) (by simp [layered])
      (List.perm_append_singleton b [c, a]).symm left right h (same.symm.trans h)
  | c =>
    exact unique_over_square (x := b) (y := a) (by simp [layered])
      ((List.Perm.swap a c []).cons b) left right h (same.symm.trans h)

/-- Declaring the `bc` square identifies the two heads and their `a` extensions. -/
theorem restoring_bc_identifies_ends :
    (layered true).step = (layered false).step ∧
    RunClass.ofRun (bc true) = RunClass.ofRun (cb true) ∧
    RunClass.ofRun (bca true) = RunClass.ofRun (cba true) := by
  have heads : RunClass.ofRun (bc true) = RunClass.ofRun (cb true) :=
    RunClass.eq_iff_flips.mpr <| .single <|
      .swap (Run.empty _ _) b c [] (by simp [layered, Run.empty]) rfl rfl
  exact ⟨rfl, heads, Snoc.functional (head := RunClass.ofRun (bc true)) (event := a)
    ⟨bc true, three, rfl, rfl, rfl⟩ ⟨cb true, three, rfl, heads.symm, rfl⟩⟩

/-- The restored automaton satisfies the full inverse law, with an actual upper half at zero. -/
theorem restored_full_inverse_with_cube :
    InverseCube (layered true) zero ∧ UpperHalf (layered true) zero b a c := by
  refine ⟨?_, by simp [UpperHalf, layered, advance]⟩
  have atLayer (r : Layer) : InverseCubeAt (layered true) r := by
    intro x m y
    cases r <;> cases x <;> cases m <;> cases y <;>
      simp [UpperHalf, LowerHalf, layered, advance]
  exact fun base => atLayer base.target

private def twoStateStep (r : Bool) : Event → Option Bool
  | a => if r then none else some true
  | b => some r
  | c => some r

/-- `a` goes from `false` to `true`; `b` and `c` loop at each state. -/
def twoState : Automaton Bool Event where
  step := twoStateStep
  declared r x y := x ≠ y ∧ (if r then x ≠ a ∧ y ≠ a else x = a ∨ y = a)
  symmetric := by
    intro r x y h
    refine ⟨h.1.symm, ?_⟩
    cases r
    · exact Or.symm h.2
    · exact And.symm h.2
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    intro r x y h
    cases r <;> cases x <;> cases y <;> simp [twoStateStep] at h ⊢

/-- Each transition map is injective on its domain. -/
theorem twoState_event_maps_injective (event : Event) {x y target : Bool}
    (hx : twoState.step x event = some target) (hy : twoState.step y event = some target) : x = y := by
  cases event <;> cases x <;> cases y <;> cases target <;> simp_all [twoState, twoStateStep]

/-- The inverse implication holds with middle `a` and fails with middle `b` at `false`. -/
theorem twoState_partial_inverse :
    (∀ r x y, UpperHalf twoState r x a y → LowerHalf twoState r x a y) ∧
    UpperHalf twoState false a b c ∧ ¬ LowerHalf twoState false a b c := by
  refine ⟨?_, by simp [UpperHalf, LowerHalf, twoState, twoStateStep]⟩
  intro r x y
  cases r <;> cases x <;> cases y <;> simp [UpperHalf, LowerHalf, twoState, twoStateStep]

/-- The two distinct loop heads both admit the same actual `a` edge into one class. -/
theorem twoState_distinct_loop_heads :
    ∃ total : RunClass twoState false, ∃ left right : EndingCell total,
      left.head ≠ right.head ∧ left.head.length = 2 ∧ right.head.length = 2 ∧
      left.head.target = false ∧ right.head.target = false ∧
      left.event = a ∧ right.event = a ∧ total.target = true ∧
      twoState.step false a = some true := by
  let bcLoop : Run twoState false := ⟨[b, c], false, rfl⟩
  let cbLoop : Run twoState false := ⟨[c, b], false, rfl⟩
  let first := bcLoop.snoc a true rfl
  let last := cbLoop.snoc a true rfl
  have path : Flips twoState false first last :=
    five_flips rfl rfl (target := true)
      (by
        intro x y z
        cases x <;> cases y <;> cases z <;> simp [twoState, twoStateStep, Automaton.execute])
      (by simp [LowerHalf, twoState, twoStateStep]) ⟨false, rfl, by simp [twoState]⟩
      ⟨false, rfl, by simp [twoState]⟩
  let total := RunClass.ofRun first
  let left : EndingCell total := ⟨RunClass.ofRun bcLoop, a, ⟨bcLoop, true, rfl, rfl, rfl⟩⟩
  let right : EndingCell total := ⟨RunClass.ofRun cbLoop, a,
    ⟨cbLoop, true, rfl, rfl, (RunClass.eq_iff_flips.mpr path).symm⟩⟩
  exact ⟨total, left, right, head_classes_distinct rfl rfl (by simp [twoState]),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.inverse_at_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inverse_at_a

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.inverse_fails_at_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inverse_fails_at_b

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.same_transition_distinct_heads' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms same_transition_distinct_heads

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.good_endings_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms good_endings_unique

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.restoring_bc_identifies_ends' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms restoring_bc_identifies_ends

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.restored_full_inverse_with_cube' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms restored_full_inverse_with_cube

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.twoState_event_maps_injective' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoState_event_maps_injective

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.twoState_partial_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms twoState_partial_inverse

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.Examples.twoState_distinct_loop_heads' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoState_distinct_loop_heads

end Minerva.Experiments.RunKoszul.EndingCells.Examples

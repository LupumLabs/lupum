import MinervaOrder.IntuitionisticPalette
import MinervaOrder.IntuitionisticBoundary
import MinervaOrder.IntuitionisticSpine
import Mathlib.Data.Fintype.Sum

/-! Supported palettes extend known worlds while preserving exact closed rows. -/

namespace MinervaOrder.Intuitionistic.Finite.Program

universe u v

variable {Atom : Type u} {W : Type v} {k : ℕ}

theorem realizes_forcing (T : Spine.LTS W Unit) (M : Intuitionistic.Model (SpineFrame.World T) Atom)
    (code : Program Atom k)
    (atoms : Atom → W → Bool) (values : Fin k → W → Bool)
    (atomTruth : ∀ a w, atoms a w = true ↔ M.Forces ⟨w⟩ (.atom a))
    (localRules : code.Local atoms values) (witnesses : code.Witnesses T.Reach values)
    (persistent : Persistent T.Reach values) :
    ∀ i w, values i w = true ↔ M.Forces ⟨w⟩ (code.formulas i) := by
  induction code with
  | nil => exact fun i => Fin.elim0 i
  | @snoc k prior node ih =>
    have earlier := ih (fun i => values i.castSucc) localRules.1 witnesses.1
      (fun i _ _ reachable truth => persistent i.castSucc reachable truth)
    intro i w
    induction i using Fin.lastCases with
    | cast i => simpa only [formulas, Fin.lastCases_castSucc] using earlier i w
    | last =>
      simp only [formulas, Fin.lastCases_last]
      cases node with
      | atom a => rw [localRules.2 w]; exact atomTruth a w
      | bot => simp [localRules.2 w, Instruction.formula, Intuitionistic.Model.Forces]
      | top => simp [localRules.2 w, Instruction.formula, Formula.top, Intuitionistic.Model.Forces]
      | and a b =>
        rw [localRules.2 w, Bool.and_eq_true]
        exact and_congr (earlier a w) (earlier b w)
      | or a b =>
        rw [localRules.2 w, Bool.or_eq_true]
        exact or_congr (earlier a w) (earlier b w)
      | imp a b =>
        constructor
        · intro truth ⟨v⟩ reachable antecedent
          exact (earlier b v).mp (localRules.2 v
            (persistent (Fin.last k) reachable truth) ((earlier a v).mpr antecedent))
        · intro holds
          cases expected : values (Fin.last k) w with
          | true => rfl
          | false =>
            obtain ⟨v, reachable, antecedent, consequent⟩ := witnesses.2 w expected
            have truth := (earlier b v).mpr (holds ⟨v⟩ reachable ((earlier a v).mp antecedent))
            exact False.elim (Bool.false_ne_true (consequent.symm.trans truth))

end MinervaOrder.Intuitionistic.Finite.Program

namespace MinervaOrder.Intuitionistic.Finite.Palette.Insertion

variable {a n k s : ℕ} {F : Frame n}

def known (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) : Palette a k n where
  atomValues := M.value
  nodeValues := code.reconstruct P M pending

def atoms (K : Palette a k n) (S : Palette a k s) (atom : Fin a) : Fin n ⊕ Fin s → Bool :=
  Sum.elim (K.atomValues atom) (S.atomValues atom)

def nodes (K : Palette a k n) (S : Palette a k s) (node : Fin k) : Fin n ⊕ Fin s → Bool :=
  Sum.elim (K.nodeValues node) (S.nodeValues node)

def Includes (K : Palette a k n) (S : Palette a k s) (w v : Fin n ⊕ Fin s) : Prop :=
  (∀ atom, atoms K S atom w = true → atoms K S atom v = true) ∧
    ∀ node, nodes K S node w = true → nodes K S node v = true

def Matches (K : Palette a k n) (S : Palette a k s) (w : Fin n) (t : Fin s) : Prop :=
  (∀ atom, K.atomValues atom w = S.atomValues atom t) ∧
    ∀ node, K.nodeValues node w = S.nodeValues node t

def Compatible (P : Presentation F) (K : Palette a k n) (S : Palette a k s) : Prop :=
  (∀ w, (P.rows w).closed = false → ∃ t, Matches K S w t) ∧
    ∀ w v, P.system.step w () v → K.Includes w v

def system (P : Presentation F) (K : Palette a k n) (S : Palette a k s) :
    Spine.LTS (Fin n ⊕ Fin s) Unit where
  step
    | .inl w, _, .inl v => P.system.step w () v
    | .inl w, _, .inr t => (P.rows w).closed = false ∧ Includes K S (.inl w) (.inr t)
    | .inr t, _, .inr u => S.access t u = true
    | .inr _, _, .inl _ => False

theorem step_includes (P : Presentation F) (K : Palette a k n) (S : Palette a k s)
    (compatible : Compatible P K S) {w v : Fin n ⊕ Fin s}
    (step : (system P K S).step w () v) : Includes K S w v := by
  cases w with
  | inl w =>
    cases v with
    | inl v => exact compatible.2 w v step
    | inr t => exact step.2
  | inr t =>
    cases v with
    | inl _ => exact False.elim step
    | inr u => exact (S.access_iff t u).mp step

theorem reach_includes (P : Presentation F) (K : Palette a k n) (S : Palette a k s)
    (compatible : Compatible P K S) {w v : Fin n ⊕ Fin s}
    (reachable : (system P K S).Reach w v) : Includes K S w v := by
  induction reachable with
  | refl => exact ⟨fun _ => id, fun _ => id⟩
  | tail _ move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    have last := step_includes P K S compatible step
    exact ⟨fun atom truth => last.1 atom (ih.1 atom truth),
      fun node truth => last.2 node (ih.2 node truth)⟩

def completion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s)
    (compatible : Compatible P (known P M code pending) S) : Completion (P.exploration M) where
  World := Fin n ⊕ Fin s
  system := system P (known P M code pending) S
  model := SpineFrame.model (system P (known P M code pending) S)
    (fun atom w => atoms (known P M code pending) S atom w = true)
    (fun atom _ _ reachable truth => (reach_includes P _ S compatible reachable).1 atom truth)
  embed := ⟨Sum.inl, Sum.inl_injective⟩
  steps step := step
  atoms _ _ := Iff.rfl
  closed w closed v step := by
    cases v with
    | inl v => exact ⟨v, step, rfl⟩
    | inr t => exact False.elim (Bool.false_ne_true (step.1.symm.trans closed))

theorem recorded_reach (P : Presentation F) (K : Palette a k n) (S : Palette a k s)
    {w v : Fin n} (accessible : F.access w v = true) :
    (system P K S).Reach (.inl w) (.inl v) := by
  have recorded := (P.access_iff_reach w v).mp accessible
  clear accessible
  induction recorded with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    exact Spine.LTS.Reach.tail (a := ()) ih step

theorem pending_reach (P : Presentation F) (K : Palette a k n) (S : Palette a k s)
    {w : Fin n} {t u : Fin s} (pending : (P.rows w).closed = false)
    (profiles : Matches K S w t) (accessible : S.access t u = true) :
    (system P K S).Reach (.inl w) (.inr u) := by
  have inclusion := (S.access_iff t u).mp accessible
  apply Spine.LTS.Reach.single (a := ())
  refine ⟨pending, ?_⟩
  constructor
  · intro atom truth
    exact inclusion.1 atom ((profiles.1 atom) ▸ truth)
  · intro node truth
    exact inclusion.2 node ((profiles.2 node) ▸ truth)

end MinervaOrder.Intuitionistic.Finite.Palette.Insertion

namespace MinervaOrder.Intuitionistic.Finite.Program

universe u

variable {Atom : Type u} {n k s : ℕ} {F : Frame n}

theorem reconstruct_local (P : Presentation F) (M : Model F Atom) (code : Program Atom k)
    (pending : Fin k → Fin n → Bool) (anonymousAtoms : Atom → Fin s → Bool)
    (anonymous : Fin k → Fin s → Bool) (localRules : code.Local anonymousAtoms anonymous)
    (profiles : ∀ w, (P.rows w).closed = false → ∃ t,
      (∀ atom, M.value atom w = anonymousAtoms atom t) ∧
        ∀ i, code.reconstruct P M pending i w = anonymous i t) :
    code.Local (fun atom => Sum.elim (M.value atom) (anonymousAtoms atom))
      (fun i => Sum.elim (code.reconstruct P M pending i) (anonymous i)) := by
  induction code with
  | nil => trivial
  | @snoc k prior node ih =>
    have priorMatches : ∀ w, (P.rows w).closed = false → ∃ t,
        (∀ atom, M.value atom w = anonymousAtoms atom t) ∧
          ∀ i, prior.reconstruct P M (fun j => pending j.castSucc) i w = anonymous i.castSucc t := by
      intro w closed
      obtain ⟨t, atoms, rows⟩ := profiles w closed
      refine ⟨t, atoms, fun i => ?_⟩
      simpa only [reconstruct, Fin.lastCases_castSucc] using rows i.castSucc
    simp only [Local, reconstruct, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine ⟨ih (fun i => pending i.castSucc) (fun i => anonymous i.castSucc) localRules.1 priorMatches, ?_⟩
    cases node with
    | atom a | bot | top | and a b | or a b =>
      intro w
      cases w with
      | inl w => rfl
      | inr t => exact localRules.2 t
    | imp a b =>
      intro w truth antecedent
      cases w with
      | inr t => exact localRules.2 t truth antecedent
      | inl w =>
        cases closed : (P.rows w).closed with
        | false =>
          obtain ⟨t, _, rows⟩ := profiles w closed
          have last := rows (Fin.last k)
          have left := rows a.castSucc
          have right := rows b.castSucc
          simp only [reconstruct, Fin.lastCases_castSucc, Fin.lastCases_last] at last left right
          exact right.trans (localRules.2 t (last.symm.trans truth) (left.symm.trans antecedent))
        | true =>
          have localTruth : futureImp F
              (prior.reconstruct P M (fun i => pending i.castSucc) a)
              (prior.reconstruct P M (fun i => pending i.castSucc) b) w = true := by
            simp only [Sum.elim, Instruction.reconstruct, Presentation.boundaryImp,
              closed, ↓reduceIte, Bool.and_eq_true] at truth
            exact truth.1
          exact (futureImp_iff _ _ w).mp localTruth w (F.refl w) antecedent

end MinervaOrder.Intuitionistic.Finite.Program

namespace MinervaOrder.Intuitionistic.Finite.Presentation

variable {n : ℕ} {F : Frame n}

theorem boundaryImp_false (P : Presentation F) (antecedent consequent pending : Fin n → Bool)
    (w : Fin n) (missing : P.boundaryImp antecedent consequent pending w = false) :
    (∃ v, F.access w v = true ∧ antecedent v = true ∧ consequent v = false) ∨
      ∃ p, F.access w p = true ∧ (P.rows p).closed = false ∧ pending p = false := by
  classical
  by_contra absent
  have holds : P.boundaryImp antecedent consequent pending w = true := by
    cases closed : (P.rows w).closed with
    | false =>
      simp only [boundaryImp, closed, Bool.false_eq_true, ↓reduceIte]
      cases bit : pending w with
      | true => rfl
      | false => exact False.elim (absent (Or.inr ⟨w, F.refl w, closed, bit⟩))
    | true =>
      simp only [boundaryImp, closed, ↓reduceIte, Bool.and_eq_true, futureImp_iff,
        List.all_eq_true, List.mem_finRange, forall_const]
      constructor
      · intro v accessible truth
        cases bit : consequent v with
        | true => rfl
        | false => exact False.elim (absent (Or.inl ⟨v, accessible, truth, bit⟩))
      · intro p
        cases accessible : F.access w p with
        | false => simp
        | true =>
          cases isClosed : (P.rows p).closed with
          | true => simp
          | false =>
            cases bit : pending p with
            | true => simp
            | false => exact False.elim (absent (Or.inr ⟨p, accessible, isClosed, bit⟩))
  exact Bool.false_ne_true (missing.symm.trans holds)

end MinervaOrder.Intuitionistic.Finite.Presentation

namespace MinervaOrder.Intuitionistic.Finite.Program

universe u

variable {Atom : Type u} {n k s : ℕ} {F : Frame n} {G : Frame s}

theorem reconstruct_witnesses (P : Presentation F) (M : Model F Atom) (code : Program Atom k)
    (pending : Fin k → Fin n → Bool) (anonymous : Fin k → Fin s → Bool)
    (reach : (Fin n ⊕ Fin s) → (Fin n ⊕ Fin s) → Prop)
    (trans : ∀ {w v z}, reach w v → reach v z → reach w z)
    (recorded : ∀ w v, F.access w v = true → reach (.inl w) (.inl v))
    (fresh : ∀ t u, G.access t u = true → reach (.inr t) (.inr u))
    (witnesses : code.Witnesses (fun t u => G.access t u = true) anonymous)
    (transport : ∀ w, (P.rows w).closed = false → ∃ t,
      (∀ i, code.reconstruct P M pending i w = anonymous i t) ∧
        ∀ u, G.access t u = true → reach (.inl w) (.inr u)) :
    code.Witnesses reach (fun i => Sum.elim (code.reconstruct P M pending i) (anonymous i)) := by
  induction code with
  | nil => trivial
  | @snoc k prior node ih =>
    have priorTransport : ∀ w, (P.rows w).closed = false → ∃ t,
        (∀ i, prior.reconstruct P M (fun j => pending j.castSucc) i w = anonymous i.castSucc t) ∧
          ∀ u, G.access t u = true → reach (.inl w) (.inr u) := by
      intro w isPending
      obtain ⟨t, rows, future⟩ := transport w isPending
      refine ⟨t, ?_, future⟩
      intro i
      simpa only [reconstruct, Fin.lastCases_castSucc] using rows i.castSucc
    simp only [Witnesses, reconstruct, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine ⟨ih (fun i => pending i.castSucc) (fun i => anonymous i.castSucc) witnesses.1 priorTransport, ?_⟩
    cases node with
    | imp a b =>
      intro w missing
      cases w with
      | inr t =>
        obtain ⟨u, accessible, antecedent, consequent⟩ := witnesses.2 t missing
        exact ⟨.inr u, fresh t u accessible, antecedent, consequent⟩
      | inl w =>
        obtain ⟨v, accessible, antecedent, consequent⟩ | ⟨p, accessible, isPending, bit⟩ :=
          P.boundaryImp_false _ _ _ w missing
        · exact ⟨.inl v, recorded w v accessible, antecedent, consequent⟩
        · obtain ⟨t, rows, future⟩ := transport p isPending
          have source := rows (Fin.last k)
          simp only [reconstruct, Fin.lastCases_last, Instruction.reconstruct,
            Presentation.boundaryImp, isPending, Bool.false_eq_true, ↓reduceIte] at source
          obtain ⟨u, reachable, antecedent, consequent⟩ := witnesses.2 t (source.symm.trans bit)
          exact ⟨.inr u, trans (recorded w p accessible) (future u reachable), antecedent, consequent⟩
    | _ => trivial

end MinervaOrder.Intuitionistic.Finite.Program

namespace MinervaOrder.Intuitionistic.Finite.Palette.Insertion

variable {a n k s : ℕ} {F : Frame n}

theorem forces_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) (i : Fin k) (w : Fin n ⊕ Fin s) :
    (completion P M code pending S compatible).model.Forces ⟨w⟩ (code.formulas i) ↔
      nodes (known P M code pending) S i w = true := by
  have localRules := code.reconstruct_local P M pending S.atomValues S.nodeValues
    supported.1 compatible.1
  have witnesses := code.reconstruct_witnesses (G := S.frame) P M pending S.nodeValues
    (system P (known P M code pending) S).Reach Relation.ReflTransGen.trans
    (fun _ _ => recorded_reach P (known P M code pending) S)
    (fun _ _ accessible => Spine.LTS.Reach.single (a := ()) accessible)
    supported.2 (by
      intro v isPending
      obtain ⟨t, profiles⟩ := compatible.1 v isPending
      exact ⟨t, profiles.2, fun _ => pending_reach P _ S isPending profiles⟩)
  exact (code.realizes_forcing (system P (known P M code pending) S)
    (completion P M code pending S compatible).model
    (atoms (known P M code pending) S) (nodes (known P M code pending) S)
    (fun _ _ => Iff.rfl) localRules witnesses
    (fun node _ _ reachable truth => (reach_includes P _ S compatible reachable).2 node truth) i w).symm

theorem forces_known_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) (i : Fin k) (w : Fin n) :
    (completion P M code pending S compatible).Forces w (code.formulas i) ↔
      code.reconstruct P M pending i w = true :=
  forces_iff P M code pending S supported compatible i (.inl w)

theorem forces_anonymous_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) (i : Fin k) (t : Fin s) :
    (completion P M code pending S compatible).model.Forces ⟨.inr t⟩ (code.formulas i) ↔
      S.nodeValues i t = true :=
  forces_iff P M code pending S supported compatible i (.inr t)

theorem closed_row (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s)
    (compatible : Compatible P (known P M code pending) S) (w : Fin n)
    (closed : (P.rows w).closed = true) (v : Fin n ⊕ Fin s) :
    (completion P M code pending S compatible).system.step (.inl w) () v ↔
      ∃ z, P.system.step w () z ∧ Sum.inl z = v := by
  constructor
  · exact (completion P M code pending S compatible).closed w closed v
  · rintro ⟨z, edge, rfl⟩
    exact edge

abbrev finite (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s)
    (compatible : Compatible P (known P M code pending) S) :
    Fintype (completion P M code pending S compatible).World :=
  inferInstanceAs (Fintype (Fin n ⊕ Fin s))

theorem cardinal (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s)
    (compatible : Compatible P (known P M code pending) S) :
    @Fintype.card (completion P M code pending S compatible).World
      (finite P M code pending S compatible) = n + s := by
  change Fintype.card (Fin n ⊕ Fin s) = n + s
  simp

theorem exists_completion (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) :
    ∃ C : Completion (P.exploration M), Finite C.World ∧
      ∀ i w, C.Forces w (code.formulas i) ↔ code.reconstruct P M pending i w = true :=
  ⟨completion P M code pending S compatible, inferInstanceAs (Finite (Fin n ⊕ Fin s)),
    forces_known_iff P M code pending S supported compatible⟩

theorem refutes_universal_forcing (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) (i : Fin k) (w : Fin n)
    (missing : code.reconstruct P M pending i w = false) :
    ¬(P.exploration M).Forces w (code.formulas i) := by
  intro universal
  have truth := (forces_known_iff P M code pending S supported compatible i w).mp
    (universal (completion P M code pending S compatible))
  exact Bool.false_ne_true (missing.symm.trans truth)

theorem refutes_universal_nonforcing (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (pending : Fin k → Fin n → Bool) (S : Palette a k s) (supported : S.Supported code)
    (compatible : Compatible P (known P M code pending) S) (i : Fin k) (w : Fin n)
    (present : code.reconstruct P M pending i w = true) :
    ¬(P.exploration M).NotForces w (code.formulas i) := by
  intro universal
  exact universal (completion P M code pending S compatible)
    ((forces_known_iff P M code pending S supported compatible i w).mpr present)

end MinervaOrder.Intuitionistic.Finite.Palette.Insertion

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.realizes_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.realizes_forcing

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.step_includes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.step_includes

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.reach_includes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.reach_includes

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.recorded_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.recorded_reach

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.pending_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.pending_reach

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.boundaryImp_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.boundaryImp_false

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_witnesses

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_known_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_known_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_anonymous_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.forces_anonymous_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.closed_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.closed_row

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.cardinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.cardinal

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.exists_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.exists_completion

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.refutes_universal_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.refutes_universal_forcing

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.Insertion.refutes_universal_nonforcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.Insertion.refutes_universal_nonforcing

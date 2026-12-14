import MinervaOrder.IntuitionisticProgram

/-! Supported finite profiles realize one shared formula program simultaneously. -/

namespace MinervaOrder.Intuitionistic.Finite

universe u v

namespace Instruction

variable {Atom : Type u} {W : Type v} {k n : ℕ}

def Local (atoms : Atom → W → Bool) (prior : Fin k → W → Bool)
    (value : W → Bool) : Instruction Atom k → Prop
  | .atom a => ∀ w, value w = atoms a w
  | .bot => ∀ w, value w = false
  | .top => ∀ w, value w = true
  | .and a b => ∀ w, value w = (prior a w && prior b w)
  | .or a b => ∀ w, value w = (prior a w || prior b w)
  | .imp a b => ∀ w, value w = true → prior a w = true → prior b w = true

def Witnesses (reach : W → W → Prop) (prior : Fin k → W → Bool)
    (value : W → Bool) : Instruction Atom k → Prop
  | .imp a b => ∀ w, value w = false →
      ∃ v, reach w v ∧ prior a v = true ∧ prior b v = false
  | _ => True

theorem evaluate_local {F : Frame n} (M : Model F Atom)
    (prior : Fin k → Fin n → Bool) (node : Instruction Atom k) :
    node.Local M.value prior (node.evaluate M prior) := by
  cases node with
  | imp a b =>
    intro w truth antecedent
    exact (futureImp_iff _ _ w).mp truth w (F.refl w) antecedent
  | _ => intro w; rfl

theorem evaluate_witnesses {F G : Frame n} (M : Model F Atom)
    (prior : Fin k → Fin n → Bool) (node : Instruction Atom k)
    (lift : ∀ w v, F.access w v = true → G.access w v = true) :
    node.Witnesses (fun w v => G.access w v = true) prior (node.evaluate M prior) := by
  cases node with
  | imp a b =>
    intro w missing
    classical
    by_contra absent
    have holds : futureImp F (prior a) (prior b) w = true := by
      apply (futureImp_iff _ _ w).mpr
      intro v accessible antecedent
      cases consequent : prior b v with
      | true => rfl
      | false => exact False.elim (absent ⟨v, lift w v accessible, antecedent, consequent⟩)
    exact Bool.false_ne_true (missing.symm.trans holds)
  | _ => trivial

end Instruction

namespace Program

variable {Atom : Type u} {W : Type v} {n : ℕ}

def Local (atoms : Atom → W → Bool) :
    {k : ℕ} → Program Atom k → (Fin k → W → Bool) → Prop
  | _, .nil, _ => True
  | _, .snoc prior node, values =>
      prior.Local atoms (fun i => values i.castSucc) ∧
        node.Local atoms (fun i => values i.castSucc) (values (Fin.last _))

def Witnesses (reach : W → W → Prop) : {k : ℕ} → Program Atom k → (Fin k → W → Bool) → Prop
  | _, .nil, _ => True
  | _, .snoc prior node, values =>
      prior.Witnesses reach (fun i => values i.castSucc) ∧
        node.Witnesses reach (fun i => values i.castSucc) (values (Fin.last _))

def Persistent {k : ℕ} (reach : W → W → Prop) (values : Fin k → W → Bool) : Prop :=
  ∀ i {w v}, reach w v → values i w = true → values i v = true

theorem evaluate_local {k : ℕ} {F : Frame n} (M : Model F Atom) (P : Program Atom k) :
    P.Local M.value (P.evaluate M) := by
  induction P with
  | nil => trivial
  | snoc prior node ih =>
    simpa only [Local, evaluate, Fin.lastCases_castSucc, Fin.lastCases_last] using
      And.intro ih (node.evaluate_local M (prior.evaluate M))

theorem evaluate_witnesses {k : ℕ} {F G : Frame n} (M : Model F Atom)
    (P : Program Atom k) (lift : ∀ w v, F.access w v = true → G.access w v = true) :
    P.Witnesses (fun w v => G.access w v = true) (P.evaluate M) := by
  induction P with
  | nil => trivial
  | snoc prior node ih =>
    simpa only [Witnesses, evaluate, Fin.lastCases_castSucc, Fin.lastCases_last] using
      And.intro ih (node.evaluate_witnesses M (prior.evaluate M) lift)

theorem realize_rows {k : ℕ} {F : Frame n} (M : Model F Atom) (P : Program Atom k)
    (values : Fin k → Fin n → Bool) (localRules : P.Local M.value values)
    (witnesses : P.Witnesses (fun w v => F.access w v = true) values)
    (persistent : Persistent (fun w v => F.access w v = true) values) :
    ∀ i w, P.evaluate M i w = values i w := by
  induction P with
  | nil => exact fun i => Fin.elim0 i
  | @snoc k prior node ih =>
    have earlier := ih (fun i => values i.castSucc) localRules.1 witnesses.1
      (fun i _ _ accessible truth => persistent i.castSucc accessible truth)
    intro i w
    induction i using Fin.lastCases with
    | cast i => simpa only [evaluate, Fin.lastCases_castSucc] using earlier i w
    | last =>
      simp only [evaluate, Fin.lastCases_last]
      cases node with
      | atom a => exact (localRules.2 w).symm
      | bot => exact (localRules.2 w).symm
      | top => exact (localRules.2 w).symm
      | and a b =>
        simp only [Instruction.evaluate, earlier]
        exact (localRules.2 w).symm
      | or a b =>
        simp only [Instruction.evaluate, earlier]
        exact (localRules.2 w).symm
      | imp a b =>
        simp only [Instruction.evaluate]
        cases expected : values (Fin.last k) w with
        | false =>
          apply Bool.eq_false_iff.mpr
          intro holds
          obtain ⟨v, accessible, antecedent, consequent⟩ := witnesses.2 w expected
          have actual := (futureImp_iff _ _ w).mp holds v accessible
          rw [earlier a v, earlier b v] at actual
          exact Bool.false_ne_true (consequent.symm.trans (actual antecedent))
        | true =>
          apply (futureImp_iff _ _ w).mpr
          intro v accessible antecedent
          rw [earlier a v] at antecedent
          rw [earlier b v]
          exact localRules.2 v (persistent (Fin.last k) accessible expected) antecedent

end Program

structure Palette (atoms nodes worlds : ℕ) where
  atomValues : Fin atoms → Fin worlds → Bool
  nodeValues : Fin nodes → Fin worlds → Bool

namespace Palette

variable {a k n : ℕ}

def Includes (S : Palette a k n) (w v : Fin n) : Prop :=
  (∀ atom, S.atomValues atom w = true → S.atomValues atom v = true) ∧
    ∀ node, S.nodeValues node w = true → S.nodeValues node v = true

def access (S : Palette a k n) (w v : Fin n) : Bool :=
  ((List.finRange a).all fun atom => !S.atomValues atom w || S.atomValues atom v) &&
    ((List.finRange k).all fun node => !S.nodeValues node w || S.nodeValues node v)

theorem access_iff (S : Palette a k n) (w v : Fin n) :
    S.access w v = true ↔ S.Includes w v := by
  simp only [access, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Includes]
  constructor
  · rintro ⟨atoms, nodes⟩
    constructor
    · intro atom truth
      simpa [truth] using atoms atom
    · intro node truth
      simpa [truth] using nodes node
  · rintro ⟨atoms, nodes⟩
    constructor
    · intro atom
      cases truth : S.atomValues atom w <;> simp_all
    · intro node
      cases truth : S.nodeValues node w <;> simp_all

def frame (S : Palette a k n) : Frame n where
  access := S.access
  refl w := (S.access_iff w w).mpr ⟨fun _ => id, fun _ => id⟩
  trans := by
    intro w v z first second
    obtain ⟨atomsFirst, nodesFirst⟩ := (S.access_iff w v).mp first
    obtain ⟨atomsSecond, nodesSecond⟩ := (S.access_iff v z).mp second
    exact (S.access_iff w z).mpr
      ⟨fun atom truth => atomsSecond atom (atomsFirst atom truth),
        fun node truth => nodesSecond node (nodesFirst node truth)⟩

def model (S : Palette a k n) : Model S.frame (Fin a) where
  value := S.atomValues
  persistent := fun atom _ _ accessible truth => ((S.access_iff _ _).mp accessible).1 atom truth

def Supported (S : Palette a k n) (P : Program (Fin a) k) : Prop :=
  P.Local S.atomValues S.nodeValues ∧ P.Witnesses (fun w v => S.access w v = true) S.nodeValues

theorem realizes (S : Palette a k n) (P : Program (Fin a) k) (supported : S.Supported P) :
    ∀ i w, P.evaluate S.model i w = S.nodeValues i w :=
  P.realize_rows S.model S.nodeValues supported.1 supported.2
    (fun node _ _ accessible truth => ((S.access_iff _ _).mp accessible).2 node truth)

theorem forces_iff (S : Palette a k n) (P : Program (Fin a) k) (supported : S.Supported P)
    (i : Fin k) (w : Fin n) :
    S.model.semantic.Forces ⟨w⟩ (P.formulas i) ↔ S.nodeValues i w = true := by
  rw [← P.evaluate_iff_forces S.model, S.realizes P supported]

theorem supported_iff (S : Palette a k n) (P : Program (Fin a) k) :
    S.Supported P ↔ ∀ i w, P.evaluate S.model i w = S.nodeValues i w := by
  constructor
  · exact S.realizes P
  · intro realizes
    have rows : S.nodeValues = P.evaluate S.model := (funext fun i => funext (realizes i)).symm
    unfold Supported
    rw [rows]
    exact ⟨P.evaluate_local S.model, P.evaluate_witnesses S.model (fun _ _ => id)⟩

def ofModel {F : Frame n} (M : Model F (Fin a)) (P : Program (Fin a) k) : Palette a k n where
  atomValues := M.value
  nodeValues := P.evaluate M

theorem ofModel_access {F : Frame n} (M : Model F (Fin a)) (P : Program (Fin a) k)
    (w v : Fin n) (accessible : F.access w v = true) :
    (ofModel M P).access w v = true :=
  ((ofModel M P).access_iff w v).mpr
    ⟨fun atom => M.persistent atom accessible, fun node => P.evaluate_persistent M node accessible⟩

theorem ofModel_supported {F : Frame n} (M : Model F (Fin a)) (P : Program (Fin a) k) :
    (ofModel M P).Supported P :=
  ⟨P.evaluate_local M, P.evaluate_witnesses (G := (ofModel M P).frame) M (ofModel_access M P)⟩

theorem ofModel_forces_iff {F : Frame n} (M : Model F (Fin a)) (P : Program (Fin a) k)
    (i : Fin k) (w : Fin n) :
    (ofModel M P).model.semantic.Forces ⟨w⟩ (P.formulas i) ↔
      M.semantic.Forces ⟨w⟩ (P.formulas i) := by
  rw [(ofModel M P).forces_iff P (ofModel_supported M P), ← P.evaluate_iff_forces M]
  rfl

end Palette

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_witnesses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.evaluate_witnesses

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.evaluate_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.evaluate_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.evaluate_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.evaluate_witnesses

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.realize_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.realize_rows

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.access_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.access_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.realizes

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.forces_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.forces_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.supported_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.supported_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.ofModel_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.ofModel_access

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.ofModel_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.ofModel_supported

/-- info: 'MinervaOrder.Intuitionistic.Finite.Palette.ofModel_forces_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Palette.ofModel_forces_iff

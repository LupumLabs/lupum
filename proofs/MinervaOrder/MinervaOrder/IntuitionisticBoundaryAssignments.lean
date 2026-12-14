import MinervaOrder.IntuitionisticBoundary
import MinervaOrder.IntuitionisticSignatureExclusions

/-! Only pending worlds and explicit implications contribute independent choices. -/

namespace MinervaOrder.Intuitionistic.Finite

variable {a n k : ℕ} {F : Frame n}

namespace Program

theorem decode_encode_reconstruct {Atom : Type} (P : Presentation F) (M : Model F Atom)
    (code : Program Atom k) (pending : Fin k → Fin n → Bool) (w : Fin n) :
    code.decode (fun atom => M.value atom w)
      (code.encode (fun i => code.reconstruct P M pending i w)) =
      fun i => code.reconstruct P M pending i w := by
  induction code with
  | nil => funext i; exact Fin.elim0 i
  | snoc prior node ih =>
    have earlier : ∀ i, prior.decode (fun atom => M.value atom w)
        (fun j => prior.reconstruct P M (fun i => pending i.castSucc)
          (prior.implicationAt j).position w) i =
        prior.reconstruct P M (fun i => pending i.castSucc) i w :=
      congrFun (ih (fun i => pending i.castSucc))
    funext i
    induction i using Fin.lastCases with
    | cast i =>
      simpa only [decode, encode, reconstruct, implicationAt, ImplicationAt.castSucc,
        Fin.lastCases_castSucc] using earlier i
    | last =>
      cases node <;> simp only [decode, encode, reconstruct, implicationAt,
        ImplicationAt.castSucc, Instruction.implicationAt, Instruction.localValue,
        Instruction.reconstruct, Fin.lastCases_castSucc, Fin.lastCases_last]
      all_goals simp only [earlier]

theorem pending_iff (P : Presentation F) (M : Model F (Fin a))
    (C : Completion (P.exploration M)) (code : Program (Fin a) k)
    (rows : Fin k → Fin n → Bool) :
    code.Pending P M C rows ↔ ∀ i : code.Implications, ∀ w, (P.rows w).closed = false →
      (rows (code.implicationAt i).position w = true ↔
        C.Forces w (code.formulas (code.implicationAt i).position)) := by
  induction code with
  | nil => simp [Pending, Implications]
  | snoc prior node ih =>
    simp only [Pending, ih, Implications, Sum.forall, implicationAt, ImplicationAt.castSucc,
      formulas, Fin.lastCases_castSucc]
    cases node <;> simp [Instruction.Pending, Instruction.Implications,
      Instruction.implicationAt, Instruction.formula]

end Program

namespace BoundaryAssignment

abbrev PendingWorld (P : Presentation F) := {w : Fin n // (P.rows w).closed = false}

abbrev Assignment (P : Presentation F) (code : Program (Fin a) k) :=
  PendingWorld P → code.Implications → Bool

theorem cardinal (P : Presentation F) (code : Program (Fin a) k) :
    Fintype.card (Assignment P code) = 2 ^ (Fintype.card (PendingWorld P) * code.impCount) := by
  simp [Assignment, Program.card_implications, ← pow_mul, Nat.mul_comm]

def bits (P : Presentation F) (code : Program (Fin a) k) (assignment : Assignment P code)
    (w : Fin n) : code.Implications → Bool :=
  if pending : (P.rows w).closed = false then assignment ⟨w, pending⟩ else fun _ => false

def inputs (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (i : Fin k) (w : Fin n) : Bool :=
  code.decode (fun atom => M.value atom w) (bits P code assignment w) i

def rows (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) : Fin k → Fin n → Bool :=
  code.reconstruct P M (inputs P M code assignment)

def profile (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (w : Fin n) : Signature a code :=
  ⟨fun atom => M.value atom w, code.encode (fun i => rows P M code assignment i w)⟩

theorem profile_values (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (assignment : Assignment P code) (w : Fin n) :
    Signature.values code (profile P M code assignment w) = fun i => rows P M code assignment i w :=
  code.decode_encode_reconstruct P M (inputs P M code assignment) w

noncomputable def actual (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) : Assignment P code :=
  fun w => (Signature.actual code C.model ⟨C.embed w.val⟩).2

theorem actual_pending (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) :
    code.Pending P M C (inputs P M code (actual P M code C)) := by
  apply (code.pending_iff P M C _).mpr
  intro i w pending
  have value := congrFun (code.encode_decode (fun atom => M.value atom w)
    (bits P code (actual P M code C) w)) i
  change inputs P M code (actual P M code C) (code.implicationAt i).position w =
    bits P code (actual P M code C) w i at value
  rw [value]
  simp only [bits, pending, ↓reduceDIte, actual]
  rw [← Signature.implication_value]
  exact Signature.actual_values_iff code C.model ⟨C.embed w⟩ _

theorem actual_rows (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (i : Fin k) (w : Fin n) :
    rows P M code (actual P M code C) i w = true ↔ C.Forces w (code.formulas i) :=
  code.reconstruct_iff P M C _ (actual_pending P M code C) i w

theorem actual_profile (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (w : Fin n) :
    profile P M code (actual P M code C) w = Signature.actual code C.model ⟨C.embed w⟩ := by
  classical
  apply Prod.ext
  · funext atom
    apply Bool.eq_iff_iff.mpr
    change M.value atom w = true ↔ decide (C.model.Forces ⟨C.embed w⟩ (.atom atom)) = true
    rw [decide_eq_true_eq]
    exact (C.atoms w atom).symm
  · funext i
    apply Bool.eq_iff_iff.mpr
    change rows P M code (actual P M code C) (code.implicationAt i).position w = true ↔
      decide (C.model.Forces ⟨C.embed w⟩ (code.formulas (code.implicationAt i).position)) = true
    simpa only [decide_eq_true_eq] using actual_rows P M code C (code.implicationAt i).position w

theorem actual_local (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (w : Fin n) :
    Signature.Local code (profile P M code (actual P M code C) w) := by
  rw [actual_profile]
  exact Signature.actual_local code C.model ⟨C.embed w⟩

theorem actual_persistent (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (w v : Fin n) (step : P.system.step w () v) :
    Signature.Includes code (profile P M code (actual P M code C) w)
      (profile P M code (actual P M code C) v) := by
  rw [actual_profile, actual_profile]
  exact Signature.actual_includes code C.model (C.reach (Spine.LTS.Reach.single (a := ()) step))

theorem actual_survives (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (C : Completion (P.exploration M)) (records : Signature.Exclusions code)
    (valid : Signature.ValidExclusions code records) (w : Fin n)
    (localRules : Signature.Local code (profile P M code (actual P M code C) w)) :
    records ⟨profile P M code (actual P M code C) w, localRules⟩ = none := by
  have same : (⟨profile P M code (actual P M code C) w, localRules⟩ : Signature.LocalType code) =
      Signature.actualType code C.model ⟨C.embed w⟩ := Subtype.ext (actual_profile P M code C w)
  rw [same]
  exact Signature.no_actual_excluded code C.model records valid ⟨C.embed w⟩

end BoundaryAssignment

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.pending_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.pending_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.cardinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.cardinal

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_pending

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_rows

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_profile

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_local

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_persistent

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.actual_survives

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.decode_encode_reconstruct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.decode_encode_reconstruct

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryAssignment.profile_values

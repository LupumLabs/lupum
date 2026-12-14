import Minerva.Experiments.FutureEvidence.BudgetedDependentClient

/-!
# Shared handles and dependent-receipt controls

The mixed interface returns `Bool` at `false` and `Fin 3` at `true`.
The same two-handle program is evaluated before and after contraction.
All overall results retain the argument of the second query as the tag of its reply.
-/

namespace Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples

abbrev bit := Data.ofType Bool
abbrev digit := Data.ofType (Fin 3)
abbrev one := Data.ofType Unit

def mixed : Bool → Data
  | false => bit
  | true => digit

abbrev Receipt := extend bit mixed

private abbrev WithBit := extend one (fun _ => bit)
private def storedBit (p : WithBit) : Bool := p.2

abbrev mixedSig : Signature Unit := ⟨fun _ => bit, fun _ => mixed⟩
abbrev bitSig : Signature Unit := ⟨fun _ => one, fun _ _ => bit⟩

/-- The two formal names have one actual origin. -/
def merge (_ : Bool) : Unit := ()

private def table (b : Bool) (t : Fin 3) : (a : Bool) → mixed a
  | false => b
  | true => t

def mixedWorld (b : Bool) (t : Fin 3) : World mixedSig := fun _ => table b t

/-- The Boolean and trit parameters describe every section of the mixed interface. -/
theorem mixedWorld_exhaustive (w : World mixedSig) : ∃ b t, w = mixedWorld b t := by
  refine ⟨w () false, w () true, ?_⟩
  funext o i
  cases o
  cases i <;> rfl

private def independent (b₀ : Bool) (t₀ : Fin 3) (b₁ : Bool) (t₁ : Fin 3) :
    World (mixedSig.pull merge) := fun o => if o then table b₁ t₁ else table b₀ t₀

/-- The second elimination gets the exact Boolean produced by the first.
Its return type changes with that Boolean. -/
def receipts : Client (mixedSig.pull merge) one (fun _ => Receipt) :=
  dlet (Γ := one) (A := fun _ => bit) (B := fun p => mixed p.2)
    (.ask (S := mixedSig.pull merge) false (fun _ => false))
    (.ask (S := mixedSig.pull merge) (Γ := WithBit) true storedBit)

def sharedReceipts : Client mixedSig one (fun _ => Receipt) := subst merge receipts id

theorem eval_receipts (w : World (mixedSig.pull merge)) :
    eval receipts w () =
      ([⟨false, false, w false false⟩, ⟨true, w false false, w true (w false false)⟩],
        ⟨w false false, w true (w false false)⟩) := rfl

theorem eval_sharedReceipts (w : World mixedSig) :
    eval sharedReceipts w () =
      ([⟨(), false, w () false⟩, ⟨(), w () false, w () (w () false)⟩],
        ⟨w () false, w () (w () false)⟩) := rfl

theorem receipt_grades :
    grade receipts false = 1 ∧ grade receipts true = 1 ∧
      push merge (grade receipts) () = 2 ∧ grade sharedReceipts () = 2 := by decide

/-- Independent selections can return each of the five elements of the dependent sum. -/
theorem independent_reaches (r : Receipt) : ∃ w, (eval receipts w ()).2 = r := by
  obtain ⟨b, z⟩ := r
  cases b with
  | false => exact ⟨independent false 0 z 0, rfl⟩
  | true => exact ⟨independent true 0 false z, rfl⟩

def SharedAllowed : Receipt → Prop
  | ⟨false, z⟩ => z = false
  | ⟨true, _⟩ => True

/-- Contraction loses exactly `(false,true)`. Its second call would read again
at the argument where the same section has just returned `false`. -/
theorem shared_reaches_iff (r : Receipt) :
    (∃ w, (eval sharedReceipts w ()).2 = r) ↔ SharedAllowed r := by
  constructor
  · rintro ⟨w, rfl⟩
    change SharedAllowed ⟨w () false, w () (w () false)⟩
    cases h : w () false with
    | false => exact h
    | true => trivial
  · obtain ⟨b, z⟩ := r
    cases b with
    | false =>
      intro h
      change z = false at h
      subst z
      exact ⟨mixedWorld false 0, rfl⟩
    | true => exact fun _ => ⟨mixedWorld true z, rfl⟩

/-- The same mixed-fibre value is reachable with independent handles and impossible after sharing. -/
theorem sharing_excludes_receipt :
    (∃ w, (eval receipts w ()).2 = ⟨false, true⟩) ∧
    ¬ ∃ w, (eval sharedReceipts w ()).2 = ⟨false, true⟩ :=
  ⟨independent_reaches _, fun h => Bool.noConfusion ((shared_reaches_iff _).mp h)⟩

/-- Two one-argument Boolean handle names are applied and the replies are compared. -/
def agreeReads : Client (bitSig.pull merge) one (fun _ => bit) :=
  .bind (A := fun _ => bit) (.ask false (fun _ => ()))
    (.bind (A := fun _ => bit) (.ask true (fun _ => ())) (.ret (fun p => p.1.2 == p.2)))

theorem independent_agreement (b : Bool) : ∃ w, (eval agreeReads w ()).2 = b := by
  cases b with
  | false => exact ⟨fun o _ => o, rfl⟩
  | true => exact ⟨fun _ _ => true, rfl⟩

theorem shared_agreement (w : World bitSig) :
    eval (subst merge agreeReads (Δ := one) id) w () =
      ([⟨(), (), w () ()⟩, ⟨(), (), w () ()⟩], true) := by
  apply Prod.ext
  · rfl
  · change (w () () == w () ()) = true
    simp

/-- The alternatives query different formal names. -/
def chooseOrigin : Client (bitSig.pull merge) bit (fun _ => bit) :=
  .branch id (.ask false (fun _ => ())) (.ask true (fun _ => ()))

/-- Join and contraction fail to commute. The inherited bound is two and
rechecking the very same substituted syntax gives one. -/
theorem contraction_strict :
    grade chooseOrigin false = 1 ∧ grade chooseOrigin true = 1 ∧
    push merge (grade chooseOrigin) () = 2 ∧ grade (subst merge chooseOrigin (Δ := bit) id) () = 1 := by
  decide

private def asDigit (b : Bool) (z : mixed b) (inTrueBranch : b = true) : Fin 3 :=
  Eq.rec (motive := fun k _ => (mixed k).carrier) z inTrueBranch

/-- The true branch queries the stored variable and converts its fibre using
the branch equality. The false branch returns the default trit. -/
def conditional : Client mixedSig one (fun _ => digit) :=
  .bind (A := fun _ => bit) (.ask (S := mixedSig) () (fun _ => false))
    (.branch storedBit
      (.bind (.ask (S := mixedSig) (Γ := refineBool WithBit storedBit true) () (fun p => p.1.2))
        (.ret (fun p => asDigit p.1.1.2 p.2 p.1.2)))
      (.ret (fun _ => 0)))

theorem conditional_false (t : Fin 3) :
    eval conditional (mixedWorld false t) () = ([⟨(), false, false⟩], 0) := rfl

theorem conditional_true (t : Fin 3) :
    eval conditional (mixedWorld true t) () = ([⟨(), false, true⟩, ⟨(), true, t⟩], t) := rfl

theorem conditional_grade : grade conditional () = 2 := rfl

private def optional {Γ : Data} (test : Γ → Bool) : Client mixedSig Γ (fun _ => digit) :=
  .branch test (.ask (S := mixedSig) () (fun _ => true)) (.ret (fun _ => 0))

abbrev Bits := extend bit (fun _ => bit)

/-- With arbitrary pure parameters both optional calls can execute. -/
def optionals : Client mixedSig Bits (fun _ => digit) :=
  .bind (optional (fun p => p.1)) (optional (fun p => !p.1.2))

/-- Ordinary value substitution supplies both parameters from one stored receipt. -/
def complementary : Client mixedSig one (fun _ => digit) :=
  .bind (A := fun _ => bit) (.ask (S := mixedSig) () (fun _ => false)) (subst (T := mixedSig) id optionals (fun p => ⟨p.2, p.2⟩))

theorem optionals_attain_both (w : World mixedSig) : count () (eval optionals w ⟨true, false⟩).1 = 2 :=
  rfl

/-- Both maxima contribute to the numerical grade, while only one optional
call executes for any fixed section. -/
theorem complementary_two_of_three (w : World mixedSig) :
    grade complementary () = 3 ∧ count () (eval complementary w ()).1 = 2 := by
  obtain ⟨b, t, rfl⟩ := mixedWorld_exhaustive w
  cases b <;> exact ⟨rfl, rfl⟩

/-- A pure local let binds the stored reply at the fibre of the earlier entry. -/
def readStored : Client (mixedSig.pull merge) Receipt (fun r => mixed r.1) :=
  .letVal (Γ := Receipt) (A := fun r => mixed r.1) (B := fun p => mixed p.1.1)
    (fun r => r.2) (.ret (fun p => p.2))

def doubleNeg (r : Receipt) : Bool := !!r.1

theorem sameTag (r : Receipt) : r.1 = doubleNeg r := by
  obtain ⟨b, z⟩ := r
  cases b <;> rfl

/-- The target tail has type `mixed (!!r.1)`, although the supplied value
inhabits `mixed r.1`. Both presentations give the same complete receipt. -/
theorem transported_stored_receipt (w : World mixedSig) (r : Receipt) :
    let σ := snocAlong (Γ := bit) (Δ := Receipt) mixed doubleNeg (fun p => p.1) sameTag (fun p => p.2)
    let out := eval (subst merge readStored σ) w r
    out.1 = [] ∧ (⟨doubleNeg r, out.2⟩ : Receipt) = r := by
  refine ⟨rfl, ?_⟩
  exact snocAlong_apply (Γ := bit) (Δ := Receipt) mixed doubleNeg (fun p => p.1) sameTag (fun p => p.2) r

/-- error: Application type mismatch: The argument
  2
has type
  Fin 3
but is expected to have type
  (mixed false).carrier
in the application
  ⟨false, 2⟩ -/
#guard_msgs in
example : Receipt := ⟨false, (2 : Fin 3)⟩

/-- error: Application type mismatch: The argument
  false
has type
  Bool
but is expected to have type
  (mixed true).carrier
in the application
  ⟨true, false⟩ -/
#guard_msgs in
example : Receipt := ⟨true, false⟩

end Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.bit

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.digit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.digit

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.one

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixed

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.Receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.Receipt

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedSig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedSig

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.bitSig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.bitSig

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.merge

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedWorld

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedWorld_exhaustive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.mixedWorld_exhaustive

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.receipts

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sharedReceipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sharedReceipts

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.eval_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.eval_receipts

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.eval_sharedReceipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.eval_sharedReceipts

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.receipt_grades' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.receipt_grades

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.independent_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.independent_reaches

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.SharedAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.SharedAllowed

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.shared_reaches_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.shared_reaches_iff

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sharing_excludes_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sharing_excludes_receipt

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.agreeReads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.agreeReads

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.independent_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.independent_agreement

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.shared_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.shared_agreement

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.chooseOrigin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.chooseOrigin

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.contraction_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.contraction_strict

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_false

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_true

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_grade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.conditional_grade

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.Bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.Bits

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.optionals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.optionals

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.complementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.complementary

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.optionals_attain_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.optionals_attain_both

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.complementary_two_of_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.complementary_two_of_three

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.readStored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.readStored

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.doubleNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.doubleNeg

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sameTag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.sameTag

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.transported_stored_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedDependentClient.Examples.transported_stored_receipt

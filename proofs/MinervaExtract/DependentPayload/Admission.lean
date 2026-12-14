import DependentPayload.Model

namespace DependentPayload

open Aeneas Aeneas.Std dependent_payload

def ValidAtoms (size : ℕ) (atoms : List Std.Usize) : Prop :=
  ∀ atom ∈ atoms, atom.val < size

def ValidRegion (size : ℕ) (clauses : List Clause) : Prop :=
  ∀ clause ∈ clauses, ValidAtoms size clause.atoms.val

def clauseValue (world : List Bool) (atoms : List Std.Usize) : Bool :=
  atoms.all fun atom => world[atom.val]?.getD false

def regionValue (world : List Bool) (clauses : List Clause) : Bool :=
  clauses.any fun clause => clauseValue world clause.atoms.val

def regionWork (clauses : List Clause) : ℕ :=
  (clauses.map fun clause => 1 + clause.atoms.val.length).sum

theorem chooseSeal_error {bits : List Bool} {lower extension input : Bool} {error : PackError}
    (refused : chooseSeal bits lower extension input = .Err error) : error = .NotAdmitted := by
  cases lower <;> cases extension <;> cases input <;> cases bits <;> simp_all [chooseSeal]

theorem clause_success {world : List Bool} {atoms : List Std.Usize}
    {remaining rest : ℕ} {enabled value : Bool}
    (returned : clauseModel world atoms remaining enabled = (.Ok value, rest)) :
    ValidAtoms world.length atoms ∧ value = (enabled && clauseValue world atoms) ∧
      remaining = rest + atoms.length := by
  induction atoms generalizing remaining enabled with
  | nil =>
    simp only [clauseModel, Prod.mk.injEq, core.result.Result.Ok.injEq] at returned
    rcases returned with ⟨rfl, rfl⟩
    simp [ValidAtoms, clauseValue]
  | cons atom atoms ih =>
    by_cases hz : remaining = 0
    · simp [clauseModel, hz] at returned
    · by_cases hn : atom.val < world.length
      · simp only [clauseModel, hz, ite_false, hn, _root_.dite_true] at returned
        obtain ⟨valid, hv, hw⟩ := ih returned
        refine ⟨?_, ?_, by simp only [List.length_cons]; omega⟩
        · simpa [ValidAtoms] using And.intro hn valid
        · simpa [clauseValue, hn, Bool.and_assoc] using hv
      · simp [clauseModel, hz, hn] at returned

theorem clause_complete {world : List Bool} {atoms : List Std.Usize}
    (valid : ValidAtoms world.length atoms) (remaining : ℕ) (enabled : Bool)
    (enough : atoms.length ≤ remaining) :
    clauseModel world atoms remaining enabled =
      (.Ok (enabled && clauseValue world atoms), remaining - atoms.length) := by
  induction atoms generalizing remaining enabled with
  | nil => simp [clauseModel, clauseValue]
  | cons atom atoms ih =>
    have hn := valid atom (by simp)
    have tail : ValidAtoms world.length atoms := fun a ha => valid a (by simp [ha])
    have hz : remaining ≠ 0 := by simp only [List.length_cons] at enough; omega
    simp only [clauseModel, hz, ite_false, hn, _root_.dite_true]
    rw [ih tail (remaining - 1) (enabled && world[atom.val]) (by simp_all; omega)]
    simp [clauseValue, hn, Bool.and_assoc, Nat.sub_sub, Nat.add_comm]

theorem region_success {world : List Bool} {clauses : List Clause}
    {remaining rest : ℕ} {enabled value : Bool}
    (returned : regionModel world clauses remaining enabled = (.Ok value, rest)) :
    ValidRegion world.length clauses ∧ value = (enabled || regionValue world clauses) ∧
      remaining = rest + regionWork clauses := by
  induction clauses generalizing remaining enabled with
  | nil =>
    simp only [regionModel, Prod.mk.injEq, core.result.Result.Ok.injEq] at returned
    rcases returned with ⟨rfl, rfl⟩
    simp [ValidRegion, regionValue, regionWork]
  | cons clause clauses ih =>
    by_cases hz : remaining = 0
    · simp [regionModel, hz] at returned
    · simp only [regionModel, hz, ite_false] at returned
      generalize hc : clauseModel world clause.atoms.val (remaining - 1) true = out at returned
      rcases out with ⟨r, restWork⟩
      cases r with
      | Err e => simp [next] at returned
      | Ok forced =>
        simp only [next] at returned
        obtain ⟨validClause, forcedEq, firstWork⟩ := clause_success hc
        obtain ⟨validTail, valueEq, lastWork⟩ := ih returned
        refine ⟨?_, ?_, ?_⟩
        · simpa [ValidRegion] using And.intro validClause validTail
        · simpa [regionValue, forcedEq, Bool.or_assoc] using valueEq
        · simp only [regionWork, List.map_cons, List.sum_cons] at *
          omega

theorem region_complete {world : List Bool} {clauses : List Clause}
    (valid : ValidRegion world.length clauses) (remaining : ℕ) (enabled : Bool)
    (enough : regionWork clauses ≤ remaining) :
    regionModel world clauses remaining enabled =
      (.Ok (enabled || regionValue world clauses), remaining - regionWork clauses) := by
  induction clauses generalizing remaining enabled with
  | nil => simp [regionModel, regionValue, regionWork]
  | cons clause clauses ih =>
    have head := valid clause (by simp)
    have tail : ValidRegion world.length clauses := fun c hc => valid c (by simp [hc])
    have work : regionWork (clause :: clauses) = 1 + clause.atoms.val.length + regionWork clauses := rfl
    have hz : remaining ≠ 0 := by rw [work] at enough; omega
    simp only [regionModel, hz, ite_false]
    rw [clause_complete head (remaining - 1) true (by rw [work] at enough; omega)]
    simp only [next, Bool.true_and]
    rw [ih tail _ _ (by rw [work] at enough; omega)]
    simp [regionValue, work, Bool.or_assoc, Nat.sub_sub, Nat.add_assoc]

structure ValidInputs (size : ℕ) (index : Index) (payload : Payload) : Prop where
  lower : ValidRegion size index.lower.clauses.val
  extension : ValidRegion size index.extension.clauses.val
  input : ValidRegion size payload.input.clauses.val

def work (index : Index) (payload : Payload) : ℕ :=
  2 + regionWork index.lower.clauses.val + regionWork index.extension.clauses.val +
    regionWork payload.input.clauses.val

private theorem next_success {A B : Type} {out : Outcome A} {k : A → ℕ → Outcome B}
    {value : B} {rest : ℕ} :
    next out k = (.Ok value, rest) ↔
      ∃ a remaining, out = (.Ok a, remaining) ∧ k a remaining = (.Ok value, rest) := by
  rcases out with ⟨r, remaining⟩
  cases r <;> simp [next]

private theorem charge_success {remaining rest : ℕ} {u : Unit}
    (returned : chargeModel remaining = (.Ok u, rest)) : remaining = rest + 1 := by
  by_cases hz : remaining = 0
  · simp [chargeModel, hz] at returned
  · simp [chargeModel, hz] at returned
    omega

theorem pack_success {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : ℕ} {record : Record}
    (returned : packModel world index payload remaining = (.Ok record, rest)) :
    ValidInputs world.val.length index payload ∧ remaining = rest + work index payload ∧
      ∃ tag, chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
        (regionValue world.val index.extension.clauses.val)
        (regionValue world.val payload.input.clauses.val) = .Ok tag ∧
        record = ⟨world, index, payload, tag⟩ := by
  unfold packModel at returned
  obtain ⟨u₁, n₁, h₁, returned⟩ := next_success.mp returned
  obtain ⟨lower, n₂, h₂, returned⟩ := next_success.mp returned
  obtain ⟨extension, n₃, h₃, returned⟩ := next_success.mp returned
  obtain ⟨input, n₄, h₄, returned⟩ := next_success.mp returned
  obtain ⟨u₅, n₅, h₅, returned⟩ := next_success.mp returned
  have first := charge_success h₁
  have last := charge_success h₅
  obtain ⟨vl, hl, wl⟩ := region_success h₂
  obtain ⟨ve, he, we⟩ := region_success h₃
  obtain ⟨vi, hi, wi⟩ := region_success h₄
  simp only [Bool.false_or] at hl he hi
  subst lower extension input
  unfold finish at returned
  split at returned
  · rename_i tag chosen
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at returned
    rcases returned with ⟨rfl, rfl⟩
    exact ⟨⟨vl, ve, vi⟩, by unfold work; omega, tag, chosen, rfl⟩
  · simp at returned

theorem pack_complete (world : Slice Bool) (index : Index) (payload : Payload)
    (valid : ValidInputs world.val.length index payload) (remaining : ℕ)
    (enough : work index payload ≤ remaining) :
    packModel world index payload remaining =
      finish world index payload (regionValue world.val index.lower.clauses.val)
        (regionValue world.val index.extension.clauses.val)
        (regionValue world.val payload.input.clauses.val) (remaining - work index payload) := by
  have hz : remaining ≠ 0 := by unfold work at enough; omega
  simp only [packModel, chargeModel, hz, ite_false, next]
  rw [region_complete valid.lower _ false (by unfold work at enough; omega)]
  simp only [Bool.false_or]
  rw [region_complete valid.extension _ false (by unfold work at enough; omega)]
  simp only [Bool.false_or]
  rw [region_complete valid.input _ false (by unfold work at enough; omega)]
  simp only [Bool.false_or]
  have last : remaining - 1 - regionWork index.lower.clauses.val -
      regionWork index.extension.clauses.val - regionWork payload.input.clauses.val ≠ 0 := by
    unfold work at enough
    omega
  simp only [last, ite_false]
  congr 1
  unfold work
  omega

end DependentPayload

/-- info: 'DependentPayload.chooseSeal_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.chooseSeal_error

/-- info: 'DependentPayload.clause_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.clause_success

/-- info: 'DependentPayload.clause_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.clause_complete

/-- info: 'DependentPayload.region_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.region_success

/-- info: 'DependentPayload.region_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.region_complete

/-- info: 'DependentPayload.pack_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.pack_success

/-- info: 'DependentPayload.pack_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.pack_complete

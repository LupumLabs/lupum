import DependentPayload.TransformCompletion

namespace DependentPayload.Transform

open Aeneas Aeneas.Std dependent_payload

structure Bounded (s : State) : Prop where
  clauses : s.clauses ≤ s.ends.length
  atoms : s.usedAtoms ≤ s.atoms.length
  bits : s.usedBits ≤ s.bits.length

structure Accounting (s t : State) (clauses atoms bits work : ℕ) : Prop where
  endsLength : t.ends.length = s.ends.length
  atomsLength : t.atoms.length = s.atoms.length
  bitsLength : t.bits.length = s.bits.length
  bounded : Bounded t
  clauses_eq : t.clauses = s.clauses + clauses
  atoms_eq : t.usedAtoms = s.usedAtoms + atoms
  bits_eq : t.usedBits = s.usedBits + bits
  work_eq : t.remaining + work = s.remaining

theorem Accounting.refl {s : State} (bounded : Bounded s) : Accounting s s 0 0 0 0 :=
  ⟨rfl, rfl, rfl, bounded, by omega, by omega, by omega, by omega⟩

theorem Accounting.trans {s t u : State} {c a b w c' a' b' w' : ℕ}
    (first : Accounting s t c a b w) (second : Accounting t u c' a' b' w') :
    Accounting s u (c + c') (a + a') (b + b') (w + w') := by
  rcases first with ⟨he, ha, hb, _, hc, hat, hbt, hw⟩
  rcases second with ⟨he', ha', hb', bound, hc', hat', hbt', hw'⟩
  exact ⟨he'.trans he, ha'.trans ha, hb'.trans hb, bound,
    by omega, by omega, by omega, by omega⟩

theorem next_success {out : Outcome} {k : State → Outcome} {t : State}
    (returned : next out k = (.Ok (), t)) :
    ∃ s, out = (.Ok (), s) ∧ k s = (.Ok (), t) := by
  rcases out with ⟨r, s⟩
  cases r with
  | Err error => simp [next] at returned
  | Ok value => cases value; exact ⟨s, rfl, returned⟩

theorem charge_accounting {s t : State} (bounded : Bounded s)
    (returned : chargeModel s = (.Ok (), t)) : Accounting s t 0 0 0 1 := by
  by_cases hz : s.remaining = 0
  · simp [chargeModel, hz] at returned
  · simp only [chargeModel, hz, ite_false, Prod.mk.injEq] at returned
    rcases returned.2 with rfl
    exact ⟨rfl, rfl, rfl, ⟨bounded.clauses, bounded.atoms, bounded.bits⟩, by simp, by simp, by simp, by dsimp; omega⟩

theorem copy_accounting {source : List Std.Usize} {s t : State} (bounded : Bounded s)
    (returned : copyModel source s = (.Ok (), t)) : Accounting s t 0 source.length 0 source.length := by
  obtain ⟨space, work, rfl⟩ := copy_success bounded.atoms returned
  have length := overwrite_length s.atoms s.usedAtoms source space
  refine ⟨rfl, length, rfl, ?_, by simp [copyResult], rfl, by simp [copyResult], ?_⟩
  · exact ⟨bounded.clauses, by simpa only [copyResult, length] using space, bounded.bits⟩
  · dsimp [copyResult]; omega

theorem emit_accounting {left right : List Std.Usize} {s t : State} (bounded : Bounded s)
    (returned : emitModel left right s = (.Ok (), t)) :
    Accounting s t 1 (left.length + right.length) 0 (1 + left.length + right.length) := by
  obtain ⟨s₁, hc, returned⟩ := next_success returned
  have ac := charge_accounting bounded hc
  change (if s₁.clauses < s₁.ends.length then next (copyModel left s₁) _
    else (.Err .ClauseCapacity, s₁)) = _ at returned
  split at returned
  next inside =>
    obtain ⟨s₂, hl, returned⟩ := next_success returned
    have al := copy_accounting ac.bounded hl
    obtain ⟨s₃, hr, returned⟩ := next_success returned
    have ar := copy_accounting al.bounded hr
    cases Prod.mk.inj returned |>.2
    have finish : Accounting s₃
        { s₃ with ends := s₃.ends.set s₃.clauses s₃.usedAtoms, clauses := s₃.clauses + 1 } 1 0 0 0 := by
      refine ⟨List.length_set, rfl, rfl, ?_, rfl, by simp, by simp, by simp⟩
      refine ⟨?_, ar.bounded.atoms, ar.bounded.bits⟩
      simp only [List.length_set]
      have := al.clauses_eq; have := ar.clauses_eq
      have := al.endsLength; have := ar.endsLength
      omega
    convert ((ac.trans al).trans ar).trans finish using 1 <;> simp
  next outside => simp at returned

theorem lower_accounting {clauses : List Clause} {s t : State} (bounded : Bounded s)
    (returned : lowerModel clauses s = (.Ok (), t)) :
    Accounting s t clauses.length (Materialization.contents clauses).flatten.length 0
      (regionCost (Materialization.contents clauses)) := by
  induction clauses generalizing s t with
  | nil => cases Prod.mk.inj returned |>.2; exact Accounting.refl bounded
  | cons clause rest ih =>
    obtain ⟨s₁, he, returned⟩ := next_success returned
    have first := emit_accounting bounded he
    have second := ih first.bounded returned
    convert first.trans second using 1 <;>
      simp [Materialization.contents, regionCost, Nat.add_assoc] <;> omega

theorem rowLoop_accounting {left : List Std.Usize} {right : List Clause} {s t : State}
    (bounded : Bounded s) (returned : rowLoopModel left right s = (.Ok (), t)) :
    Accounting s t right.length (right.map (fun c => left ++ c.atoms.val)).flatten.length 0
      (regionCost (right.map (fun c => left ++ c.atoms.val))) := by
  induction right generalizing s t with
  | nil => cases Prod.mk.inj returned |>.2; exact Accounting.refl bounded
  | cons clause rest ih =>
    obtain ⟨s₁, he, returned⟩ := next_success returned
    have first := emit_accounting bounded he
    have second := ih first.bounded returned
    convert first.trans second using 1 <;> simp [regionCost, Nat.add_assoc] <;> omega

theorem row_accounting {left : List Std.Usize} {right : List Clause} {s t : State}
    (bounded : Bounded s) (returned : rowModel left right s = (.Ok (), t)) :
    Accounting s t right.length (right.map (fun c => left ++ c.atoms.val)).flatten.length 0
      (1 + regionCost (right.map (fun c => left ++ c.atoms.val))) := by
  obtain ⟨s₁, hc, returned⟩ := next_success returned
  have first := charge_accounting bounded hc
  have second := rowLoop_accounting first.bounded returned
  simpa only [Nat.zero_add] using first.trans second

theorem product_accounting {left right : List Clause} {s t : State} (bounded : Bounded s)
    (returned : productModel right left s = (.Ok (), t)) :
    Accounting s t
      (Materialization.product (Materialization.contents left) (Materialization.contents right)).length
      (Materialization.product (Materialization.contents left) (Materialization.contents right)).flatten.length 0
      (left.length + regionCost (Materialization.product (Materialization.contents left) (Materialization.contents right))) := by
  induction left generalizing s t with
  | nil => cases Prod.mk.inj returned |>.2; exact Accounting.refl bounded
  | cons clause rest ih =>
    obtain ⟨s₁, hr, returned⟩ := next_success returned
    have first := row_accounting bounded hr
    have second := ih first.bounded returned
    convert first.trans second using 1 <;>
      simp only [product_cons, List.length_append, List.length_map, List.flatten_append,
        regionCost_append, List.length_cons]
    all_goals omega

theorem flip_accounting {source : List Bool} {s t : State} (bounded : Bounded s)
    (returned : flipModel source s = (.Ok (), t)) : Accounting s t 0 0 source.length source.length := by
  induction source generalizing s t with
  | nil => cases Prod.mk.inj returned |>.2; exact Accounting.refl bounded
  | cons bit rest ih =>
    obtain ⟨s₁, hc, returned⟩ := next_success returned
    have first := charge_accounting bounded hc
    change (if s₁.usedBits < s₁.bits.length then flipModel rest _ else (.Err .BitCapacity, s₁)) = _ at returned
    split at returned
    next inside =>
      have write : Accounting s₁
          { s₁ with bits := s₁.bits.set s₁.usedBits (!bit), usedBits := s₁.usedBits + 1 } 0 0 1 0 := by
        exact ⟨rfl, rfl, List.length_set,
          ⟨first.bounded.clauses, first.bounded.atoms, by simp only [List.length_set]; omega⟩,
          by simp, by simp, rfl, by simp⟩
      have rest := ih write.bounded returned
      convert (first.trans write).trans rest using 1 <;> simp <;> omega
    next outside => simp at returned

theorem fill_accounting {source : Record} {s t : State} (bounded : Bounded s)
    (returned : fillModel source s = (.Ok (), t)) :
    Accounting s t (Materialization.output source.index source.payload).length
      (Materialization.output source.index source.payload).flatten.length source.payload.bits.val.length
      (transformCost source) := by
  obtain ⟨s₁, hc, returned⟩ := next_success returned
  have first := charge_accounting bounded hc
  obtain ⟨s₂, hl, returned⟩ := next_success returned
  have lower := lower_accounting first.bounded hl
  obtain ⟨s₃, hp, returned⟩ := next_success returned
  have product := product_accounting lower.bounded hp
  obtain ⟨s₄, hf, returned⟩ := next_success returned
  have flip := flip_accounting product.bounded hf
  have last := charge_accounting flip.bounded returned
  convert (((first.trans lower).trans product).trans flip).trans last using 1 <;>
    simp [Materialization.output, Materialization.contents, List.flatten_append,
      transformCost, regionCost_append, Nat.add_assoc]
  all_goals omega

theorem fill_success {source : Record} {s t : State} (bounded : Bounded s)
    (returned : fillModel source s = (.Ok (), t)) : t = fillResult source s := by
  have account := fill_accounting bounded returned
  have complete := fill_complete source s
    (by rw [← account.clauses_eq, ← account.endsLength]; exact account.bounded.clauses)
    (by rw [← account.atoms_eq, ← account.atomsLength]; exact account.bounded.atoms)
    (by rw [← account.bits_eq, ← account.bitsLength]; exact account.bounded.bits)
    (by have := account.work_eq; omega)
  rw [returned] at complete
  exact Prod.mk.inj complete |>.2

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.Accounting.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Accounting.refl

/-- info: 'DependentPayload.Transform.Accounting.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.Accounting.trans

/-- info: 'DependentPayload.Transform.next_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.next_success

/-- info: 'DependentPayload.Transform.charge_accounting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.charge_accounting

/-- info: 'DependentPayload.Transform.copy_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.copy_accounting

/-- info: 'DependentPayload.Transform.emit_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.emit_accounting

/-- info: 'DependentPayload.Transform.lower_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.lower_accounting

/-- info: 'DependentPayload.Transform.rowLoop_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.rowLoop_accounting

/-- info: 'DependentPayload.Transform.row_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.row_accounting

/-- info: 'DependentPayload.Transform.product_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.product_accounting

/-- info: 'DependentPayload.Transform.flip_accounting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.flip_accounting

/-- info: 'DependentPayload.Transform.fill_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.fill_accounting

/-- info: 'DependentPayload.Transform.fill_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.fill_success

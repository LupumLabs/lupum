import Intuit.Dense.LocalityScan
import Intuit.Dense.ReconstructRefusal
import Intuit.Dense.CaseMeaning

/-! Finite selection schedules and independently specified work. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result intuit
open _root_.Intuit _root_.Intuit.Dense

/-- A schedule entry pays its cost before selecting an optional answer. -/
def search {α : Type} (entry : ℕ → ℕ × Option α) : ℕ → ℕ → ℕ × Option α
  | 0, _ => (0, none)
  | count + 1, position =>
      let current := entry position
      match current.2 with
      | some answer => (current.1, some answer)
      | none =>
          let later := search entry count (position + 1)
          (current.1 + later.1, later.2)

/-- The finite plan is independent of the caller's allowance. -/
def Exact {α : Type} (initial : error.Budget) (cost : ℕ) (answer : α) :
    core.result.Result (α × error.Budget) error.Refusal → Prop
  | .Err refusal => refusal = Intuit.workRefusal ∧ initial.remaining.val < cost
  | .Ok (value, rest) => value = answer ∧ rest.remaining.val + cost = initial.remaining.val

theorem exact_success_iff {α : Type} {initial : error.Budget} {cost : ℕ} {answer : α}
    {result : core.result.Result (α × error.Budget) error.Refusal}
    (exact : Exact initial cost answer result) :
    (∃ rest, result = .Ok (answer, rest)) ↔ cost ≤ initial.remaining.val := by
  cases result with
  | Err refusal =>
      constructor
      · rintro ⟨rest, impossible⟩; cases impossible
      · intro enough
        have short := exact.2
        omega
  | Ok pair =>
      rcases pair with ⟨value, rest⟩
      obtain ⟨rfl, spent⟩ := exact
      exact iff_of_true ⟨rest, rfl⟩ (by omega)

theorem search_cost_ge {α : Type} (entry : ℕ → ℕ × Option α) (count position : ℕ)
    (positive : 0 < count) : (entry position).1 ≤ (search entry count position).1 := by
  cases count with
  | zero => omega
  | succ count => cases h : (entry position).2 <;> simp [search, h]

theorem search_bound {α : Type} (entry : ℕ → ℕ × Option α) (count position bound : ℕ)
    (bounded : ∀ i, position ≤ i → i < position + count → (entry i).1 ≤ bound) :
    (search entry count position).1 ≤ count * bound := by
  induction count generalizing position with
  | zero => simp [search]
  | succ count ih =>
      have first := bounded position le_rfl (by omega)
      have later := ih (position + 1) (fun i lo hi => bounded i (by omega) (by omega))
      cases h : (entry position).2 <;> simp only [search, h]
      · nlinarith
      · nlinarith

theorem search_none_iff {α : Type} (entry : ℕ → ℕ × Option α) (count position : ℕ) :
    (search entry count position).2 = none ↔
      ∀ i, position ≤ i → i < position + count → (entry i).2 = none := by
  induction count generalizing position with
  | zero => simp [search]; omega
  | succ count ih =>
      cases first : (entry position).2 with
      | some answer =>
          simp only [search, first, reduceCtorEq, false_iff]
          intro all
          have impossible := all position le_rfl (by omega)
          rw [first] at impossible
          cases impossible
      | none =>
          simp only [search, first]
          rw [ih]
          constructor
          · intro later i lo hi
            by_cases same : i = position
            · simpa [same] using first
            · exact later i (by omega) (by omega)
          · intro all i lo hi
            exact all i (by omega) (by omega)

theorem search_some {α : Type} (entry : ℕ → ℕ × Option α) (count position : ℕ) (answer : α)
    (chosen : (search entry count position).2 = some answer) :
    ∃ i, position ≤ i ∧ i < position + count ∧ (entry i).2 = some answer ∧
      ∀ j, position ≤ j → j < i → (entry j).2 = none := by
  induction count generalizing position with
  | zero => simp [search] at chosen
  | succ count ih =>
      cases first : (entry position).2 with
      | some value =>
          have same : value = answer := by simpa [search, first] using chosen
          subst value
          exact ⟨position, le_rfl, by omega, first, by intro j lo hi; omega⟩
      | none =>
          have later : (search entry count (position + 1)).2 = some answer := by
            simpa [search, first] using chosen
          obtain ⟨i, lo, hi, hit, absent⟩ := ih (position + 1) later
          refine ⟨i, by omega, by omega, hit, ?_⟩
          intro j lower before
          by_cases same : j = position
          · simpa [same] using first
          · exact absent j (by omega) before

/-- The first failed implication law determines the exact locality charge. -/
noncomputable def localityWork (nodes : Slice formula.Node) (values : Slice Bool) : ℕ :=
  if bad : ∃ i < nodes.val.length,
      Locality.obeys values i (nodes.val.getD i .Bottom) = false
  then Nat.find bad + 1
  else nodes.val.length

theorem localityWork_le (nodes : Slice formula.Node) (values : Slice Bool) :
    localityWork nodes values ≤ nodes.val.length := by
  unfold localityWork
  split
  · rename_i bad
    have first := Nat.find_spec bad
    omega
  · exact le_rfl

theorem localityWork_of_prefix (nodes : Slice formula.Node) (values : Slice Bool)
    (priorLaw : Locality.Prefix nodes values nodes.val.length) :
    localityWork nodes values = nodes.val.length := by
  unfold localityWork
  split
  · rename_i bad
    obtain ⟨i, inside, fails⟩ := bad
    have holds := priorLaw i inside
    rw [fails] at holds
    cases holds
  · rfl

theorem localityWork_of_first (nodes : Slice formula.Node) (values : Slice Bool) (position : ℕ)
    (inside : position < nodes.val.length) (priorLaw : Locality.Prefix nodes values position)
    (fails : Locality.obeys values position (nodes.val.getD position .Bottom) = false) :
    localityWork nodes values = position + 1 := by
  have bad : ∃ i < nodes.val.length,
      Locality.obeys values i (nodes.val.getD i .Bottom) = false := ⟨position, inside, fails⟩
  rw [localityWork, dif_pos bad]
  congr 1
  apply Nat.le_antisymm
  · exact Nat.find_min' bad ⟨inside, fails⟩
  · by_contra impossible
    have first := Nat.find_spec bad
    have holds := priorLaw (Nat.find bad) (by omega)
    rw [first.2] at holds
    cases holds

theorem localityWork_after_prefix (nodes : Slice formula.Node) (values : Slice Bool) (work : ℕ)
    (short : work < nodes.val.length) (priorLaw : Locality.Prefix nodes values work) :
    work < localityWork nodes values := by
  unfold localityWork
  split
  · rename_i bad
    have first := Nat.find_spec bad
    have lower : work ≤ Nat.find bad := by
      by_contra impossible
      have holds := priorLaw (Nat.find bad) (by omega)
      rw [first.2] at holds
      cases holds
    omega
  · exact short

theorem locality_exact (decoded : dense.decode.DenseValues)
    (valid : Intuit.Formula.Valid decoded.signature.layout.subject.query.formula.atoms.val
      decoded.signature.layout.subject.query.formula.nodes)
    (capacity : decoded.signature.layout.subject.query.formula.nodes.val.length ≤ decoded.values.val.length)
    (initial : error.Budget) :
    ∃ result, dense.locality.scan decoded initial = ok result ∧
      (match result with
       | .Err refusal => refusal = Intuit.workRefusal ∧ initial.remaining.val <
           localityWork decoded.signature.layout.subject.query.formula.nodes decoded.values
       | .Ok (flag, rest) =>
           rest.remaining.val + localityWork decoded.signature.layout.subject.query.formula.nodes decoded.values =
             initial.remaining.val ∧
           (flag = true ↔ Locality.Prefix decoded.signature.layout.subject.query.formula.nodes
             decoded.values decoded.signature.layout.subject.query.formula.nodes.val.length)) := by
  obtain ⟨result, actual, outcome⟩ := Locality.scan_run decoded valid capacity initial
  refine ⟨result, actual, ?_⟩
  cases result with
  | Err refusal => exact ⟨outcome.1, localityWork_after_prefix _ _ _ outcome.2.1 outcome.2.2⟩
  | Ok pair =>
      rcases pair with ⟨flag, rest⟩
      cases flag with
      | true =>
          rw [localityWork_of_prefix _ _ outcome.2]
          exact ⟨outcome.1, iff_of_true rfl outcome.2⟩
      | false =>
          obtain ⟨position, inside, priorLaw, fails, spent⟩ := outcome
          rw [localityWork_of_first _ _ position inside priorLaw fails]
          refine ⟨spent, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          intro lawful
          have holds := lawful position inside
          rw [fails] at holds
          cases holds


open MinervaOrder.Intuitionistic.Finite

noncomputable def profileValues (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world : Std.Usize) : Slice Bool :=
  ⟨List.ofFn (Signature.values (BoundaryCoverage.program (Profile.subject rows) checked)
    (Profile.rowProfile rows checked world)), by
    simp only [List.length_ofFn]
    exact (Profile.dag rows).nodes.property⟩

noncomputable def localProfileWork (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world : Std.Usize) : ℕ :=
  Profile.work rows + (Profile.dag rows).nodes.val.length +
    localityWork (Profile.dag rows).nodes (profileValues rows checked world)

theorem localProfileWork_bound (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world : Std.Usize) :
    localProfileWork rows checked world ≤ Cases.profileWork rows := by
  have := localityWork_le (Profile.dag rows).nodes (profileValues rows checked world)
  dsimp only [localProfileWork, Cases.profileWork]
  omega

theorem profileValues_eq (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (world : Std.Usize) (values : Slice Bool)
    (length : values.val.length = (Profile.dag rows).nodes.val.length)
    (meaning : ∀ i : Fin (Profile.dag rows).nodes.val.length, values.val.getD i.val false =
      Signature.values (BoundaryCoverage.program (Profile.subject rows) checked)
        (Profile.rowProfile rows checked world) i) :
    values = profileValues rows checked world := by
  apply Subtype.ext
  apply List.ext_getElem
  · simpa only [profileValues, List.length_ofFn] using length
  · intro i first second
    have sameValue := meaning ⟨i, by omega⟩
    simpa only [List.getD_eq_getElem (hn := first), profileValues, List.getElem_ofFn] using sameValue

theorem local_profile_exact (rows : dense.reconstruct.DenseRows)
    (matched : Matches (Profile.subject rows) rows.assignment.layout)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (storage : (Profile.dag rows).nodes.val.length * (Profile.worlds rows).val ≤ rows.values.val.length)
    (world : Std.Usize) (inside : world.val < (Profile.worlds rows).val)
    (scratch : Slice Bool) (capacity : (Profile.dag rows).nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ pair, dense.universal.local_profile rows world scratch initial = ok pair ∧
      Intuit.Preserves scratch pair.2 0 (Profile.dag rows).nodes.val.length ∧
      (match pair.1 with
       | .Err refusal => refusal = Intuit.workRefusal ∧ initial.remaining.val < localProfileWork rows checked world
       | .Ok (none, _) => False
       | .Ok (some (signature, flag), rest) => Profile.View rows world signature ∧
           rest.remaining.val + localProfileWork rows checked world = initial.remaining.val ∧
           (flag = true ↔ Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
             (Profile.rowProfile rows checked world))) := by
  obtain ⟨result, profiled, outcome⟩ := Profile.budget_run rows matched checked storage world initial
  rw [dense.universal.local_profile, profiled]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, Intuit.preserves_refl _ _ _, outcome.1,
        by have := outcome.2.2; dsimp only [localProfileWork, Profile.dag, Profile.subject]; omega⟩
  | Ok pair =>
      rcases pair with ⟨profile, middle⟩
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases profile with
      | none => exact False.elim ((not_le_of_gt inside) outcome.1)
      | some signature =>
          simp only []
          obtain ⟨_, view, profileSpent⟩ := outcome
          rcases signature with ⟨layout, index⟩
          have retained := view.layout
          dsimp only at retained
          subst layout
          obtain ⟨⟨decodedResult, after⟩, decodedRun, decodedOutcome⟩ :=
            Decode.budget_run ⟨rows.assignment.layout, index⟩ view.valid checked scratch middle
          have frame := Decode.budget_preserves ⟨rows.assignment.layout, index⟩ view.valid checked
            scratch after middle decodedResult decodedRun
          rw [decodedRun]
          simp only [bind_tc_ok, uncurry_apply_pair]
          cases decodedResult with
          | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok]
              rcases decodedOutcome with short | refused
              · have bad := short.1
                dsimp only [Profile.dag, Profile.subject] at capacity bad
                omega
              · have short : middle.remaining.val < (Profile.dag rows).nodes.val.length := refused.2.1
                exact ⟨_, rfl, frame, refused.2.2.1,
                  by dsimp only [localProfileWork]; omega⟩
          | Ok pair =>
              rcases pair with ⟨decoded, next⟩
              have decodeSpent : next.remaining.val + (Profile.dag rows).nodes.val.length = middle.remaining.val :=
                decodedOutcome.2.1
              obtain ⟨same, length, meaning⟩ := Decode.budget_semantic
                ⟨rows.assignment.layout, index⟩ view.valid checked scratch after middle next decoded decodedRun
              have numbered := Profile.numbered rows checked world index view
              rw [numbered] at meaning
              have valuesSame := profileValues_eq rows checked world decoded.values length meaning

              have valid : Intuit.Formula.Valid decoded.signature.layout.subject.query.formula.atoms.val
                  decoded.signature.layout.subject.query.formula.nodes := by
                rw [same]
                exact Decode.nodesValid ⟨rows.assignment.layout, index⟩ checked
              obtain ⟨localResult, localRun, localOutcome⟩ := locality_exact decoded valid
                (by rw [same, length]) next
              rw [same, valuesSame] at localOutcome
              simp only [bind_tc_ok, uncurry_apply_pair, localRun]
              cases localResult with
              | Err refusal =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from, bind_tc_ok]
                  have short : next.remaining.val < localityWork (Profile.dag rows).nodes
                      (profileValues rows checked world) := localOutcome.2
                  exact ⟨_, rfl, frame, localOutcome.1,
                    by dsimp only [localProfileWork]; omega⟩
              | Ok pair =>
                  rcases pair with ⟨flag, rest⟩
                  have valuesMeaning : ∀ i : Fin (Profile.dag rows).nodes.val.length,
                      (profileValues rows checked world).val.getD i.val false =
                        Signature.values (BoundaryCoverage.program (Profile.subject rows) checked)
                          (Profile.rowProfile rows checked world) i := by
                    intro i
                    simp [profileValues, i.isLt]
                  have law : Locality.Prefix (Profile.dag rows).nodes (profileValues rows checked world)
                      (Profile.dag rows).nodes.val.length ↔
                      Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
                        (Profile.rowProfile rows checked world) := by
                    exact (Locality.prefix_iff_implications _
                      (Frontier.Check.subject (Profile.subject rows) checked).nodes
                      (profileValues rows checked world)).trans
                      (by simpa only [numbered] using
                        (Predicates.local_values ⟨rows.assignment.layout, index⟩ view.valid checked
                          (profileValues rows checked world) (by intro i; rw [numbered]; exact valuesMeaning i)).symm)
                  refine ⟨_, rfl, frame, view, ?_, localOutcome.2.trans law⟩
                  have localSpent : rest.remaining.val + localityWork (Profile.dag rows).nodes
                      (profileValues rows checked world) = next.remaining.val := localOutcome.1
                  dsimp only [localProfileWork]
                  omega

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.search' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.search

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Exact

/-- info: 'Minerva.Verification.Intuit.DenseProduction.exact_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.exact_success_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.search_cost_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.search_cost_ge

/-- info: 'Minerva.Verification.Intuit.DenseProduction.search_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.search_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.search_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.search_none_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.search_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.search_some

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localityWork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localityWork

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localityWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localityWork_le

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localityWork_of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localityWork_of_prefix

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localityWork_of_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localityWork_of_first

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localityWork_after_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localityWork_after_prefix

/-- info: 'Minerva.Verification.Intuit.DenseProduction.locality_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.locality_exact

/-- info: 'Minerva.Verification.Intuit.DenseProduction.profileValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.profileValues

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localProfileWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localProfileWork

/-- info: 'Minerva.Verification.Intuit.DenseProduction.localProfileWork_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.localProfileWork_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.profileValues_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.profileValues_eq

/-- info: 'Minerva.Verification.Intuit.DenseProduction.local_profile_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.local_profile_exact

import Vav.SubstitutionExecution

/-! Exact bounded measurement passes for witness-preserving substitution. -/

namespace Vav.SubstitutionPreflight

open Aeneas Aeneas.Std Result vav_core Indexed SubstitutionExecution

/-- The three independent costs of the same intrinsic term. -/
structure Measures {arity : Nat} (size : substitution.Size) (indexed : Indexed.Term arity) : Prop where
  nodes : size.nodes.val = indexed.measure.nodes
  depth : size.depth.val = indexed.measure.depth
  bytes : size.bytes.val = indexed.encodingBytes

def WithinBudget {arity : Nat} (indexed : Indexed.Term arity) : Prop :=
  indexed.measure.nodes ≤ 193 ∧ indexed.measure.depth ≤ 32 ∧ indexed.encodingBytes ≤ 262144

theorem literal_measures {arity : Nat} (value : Bool) :
    ∃ size, substitution.Size.literal value = ok size ∧
      Measures size (.lit value : Indexed.Term arity) := by
  cases value <;> exact ⟨_, rfl, ⟨rfl, rfl, rfl⟩⟩

theorem parameter_measures {arity : Nat} (index : Usize) (bound : index.val < arity)
    (budget : WithinBudget (.param ⟨index.val, bound⟩ : Indexed.Term arity)) :
    ∃ size, substitution.Size.parameter index = ok (.Ok size) ∧
      Measures size (.param ⟨index.val, bound⟩ : Indexed.Term arity) := by
  have costBound : 13 + 7 * index.val ≤ 262144 := budget.2.2
  have exactMul := Usize.checked_mul_bv_spec index 7#usize
  cases computed : Usize.checked_mul index 7#usize with
  | none => simp only [computed] at exactMul; scalar_tac
  | some cost =>
    simp only [computed] at exactMul
    obtain ⟨bytes, added, bytesValue⟩ := add_bounded cost 13#usize (by scalar_tac)
    let size : substitution.Size := ⟨1#usize, 1#usize, bytes⟩
    have measured : Measures size (.param ⟨index.val, bound⟩ : Indexed.Term arity) := by
      refine ⟨rfl, rfl, ?_⟩
      change bytes.val = 13 + 7 * index.val
      scalar_tac
    have accepted := (size_bounded_iff size).mpr
      ⟨by simpa only [measured.nodes] using budget.1,
       by simpa only [measured.depth] using budget.2.1,
       by simpa only [measured.bytes] using budget.2.2⟩
    exact ⟨size, by simp only [substitution.Size.parameter, computed, lift, bind_tc_ok,
      added, core.result.Result.Insts.CoreOpsTry.branch]; exact accepted, measured⟩

theorem branch_measures {arity : Nat} {condition yes no : substitution.Size}
    {c y n : Indexed.Term arity} (mc : Measures condition c) (my : Measures yes y)
    (mn : Measures no n) (budget : WithinBudget (.branch c y n)) :
    ∃ size, substitution.Size.branch condition yes no = ok (.Ok size) ∧
      Measures size (.branch c y n) := by
  have nodesBound : 1 + condition.nodes.val + yes.nodes.val + no.nodes.val ≤ 193 := by
    rw [mc.nodes, my.nodes, mn.nodes]
    exact budget.1
  have depthBound : 1 + max condition.depth.val (max yes.depth.val no.depth.val) ≤ 32 := by
    rw [mc.depth, my.depth, mn.depth]
    exact budget.2.1
  have bytesBound : 11 + condition.bytes.val + yes.bytes.val + no.bytes.val ≤ 262144 := by
    rw [mc.bytes, my.bytes, mn.bytes]
    exact budget.2.2
  obtain ⟨nodesCY, addCY, valCY⟩ := add_bounded condition.nodes yes.nodes (by scalar_tac)
  obtain ⟨nodesCYN, addCYN, valCYN⟩ := add_bounded nodesCY no.nodes (by scalar_tac)
  obtain ⟨nodes, addNodes, valNodes⟩ := add_bounded nodesCYN 1#usize (by scalar_tac)
  let first := if condition.depth > yes.depth then condition.depth else yes.depth
  let deepest := if first > no.depth then first else no.depth
  have firstValue : first.val = max condition.depth.val yes.depth.val := by
    dsimp [first]; split <;> scalar_tac
  have deepestValue : deepest.val = max condition.depth.val (max yes.depth.val no.depth.val) := by
    dsimp [deepest]; split <;> scalar_tac
  obtain ⟨depth, addDepth, valDepth⟩ := add_bounded deepest 1#usize (by scalar_tac)
  obtain ⟨bytesCY, addBytesCY, valBytesCY⟩ := add_bounded condition.bytes yes.bytes (by scalar_tac)
  obtain ⟨bytesCYN, addBytesCYN, valBytesCYN⟩ := add_bounded bytesCY no.bytes (by scalar_tac)
  obtain ⟨bytes, addBytes, valBytes⟩ := add_bounded bytesCYN 11#usize (by scalar_tac)
  let size : substitution.Size := ⟨nodes, depth, bytes⟩
  have measured : Measures size (.branch c y n) := by
    constructor
    · change nodes.val = 1 + c.measure.nodes + y.measure.nodes + n.measure.nodes
      rw [← mc.nodes, ← my.nodes, ← mn.nodes]; scalar_tac
    · change depth.val = 1 + max c.measure.depth (max y.measure.depth n.measure.depth)
      rw [← mc.depth, ← my.depth, ← mn.depth]; scalar_tac
    · change bytes.val = 11 + c.encodingBytes + y.encodingBytes + n.encodingBytes
      rw [← mc.bytes, ← my.bytes, ← mn.bytes]; scalar_tac
  have accepted := (size_bounded_iff size).mpr
    ⟨by simpa only [measured.nodes] using budget.1,
       by simpa only [measured.depth] using budget.2.1,
       by simpa only [measured.bytes] using budget.2.2⟩
  have firstRun : (if condition.depth > yes.depth then ok condition.depth else ok yes.depth :
      Result Usize) = ok first := by dsimp [first]; split <;> rfl
  have deepestRun : (if first > no.depth then ok first else ok no.depth : Result Usize) =
      ok deepest := by dsimp [deepest]; split <;> rfl
  refine ⟨size, ?_, measured⟩
  simpa only [substitution.Size.branch, addCY, addCYN, addNodes, firstRun, deepestRun,
    addDepth, addBytesCY, addBytesCYN, addBytes, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch] using accepted

theorem branch_children {arity : Nat} {c y n : Indexed.Term arity}
    (budget : WithinBudget (.branch c y n)) :
    WithinBudget c ∧ WithinBudget y ∧ WithinBudget n := by
  simp only [WithinBudget, Term.measure, Term.measureWith, Indexed.Size.branch,
    Term.encodingBytes, Term.encodingBytesWith] at *
  omega

theorem measure_shifted {arity : Nat} {lowered : core.Term} {indexed : Indexed.Term arity}
    (encodes : Encodes lowered indexed)
    (budget : WithinBudget (indexed.substitute (fun slot => .param slot.succ))) :
    ∃ size, substitution.measure_shifted lowered = ok (.Ok size) ∧
      Measures size (indexed.substitute (fun slot => .param slot.succ)) := by
  induction encodes with
  | literal value =>
      obtain ⟨size, measured, exactSize⟩ := literal_measures (arity := arity + 1) value
      exact ⟨size, by simp only [substitution.measure_shifted, measured, bind_tc_ok], exactSize⟩
  | parameter index bound =>
      have costBound : 13 + 7 * (index.val + 1) ≤ 262144 := budget.2.2
      obtain ⟨next, added, nextValue⟩ := add_bounded index 1#usize (by scalar_tac)
      have nextBound : next.val < arity + 1 := by scalar_tac
      have slotEq : (⟨next.val, nextBound⟩ : Fin (arity + 1)) =
          (⟨index.val, bound⟩ : Fin arity).succ := Fin.ext (by change next.val = index.val + 1; scalar_tac)
      obtain ⟨size, measured, exactSize⟩ := parameter_measures next nextBound
        (by simpa only [slotEq, Term.substitute] using budget)
      refine ⟨size, ?_, ?_⟩
      · simp only [substitution.measure_shifted, added, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch, measured]
      · simpa only [slotEq, Term.substitute] using exactSize
  | conditional _ _ _ ihc ihy ihn =>
      obtain ⟨bc, byes, bn⟩ := branch_children budget
      obtain ⟨c, hc, mc⟩ := ihc bc
      obtain ⟨y, hy, my⟩ := ihy byes
      obtain ⟨n, hn, mn⟩ := ihn bn
      obtain ⟨size, measured, exactSize⟩ := branch_measures mc my mn budget
      exact ⟨size, by simp only [substitution.measure_shifted, hc, hy, hn, measured,
        bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch], exactSize⟩

/-- The measured context retains every lifted replacement, including unused entries. -/
structure MeasuredReplacements {source target : Nat} (σ : Substitution source target)
    (sizes : Slice substitution.Size) : Prop where
  count : sizes.val.length = source
  entry : ∀ slot : Fin source, ∃ size, sizes.val[slot.val]? = some size ∧
    Measures size ((σ slot).substitute (fun index => .param index.succ))

theorem measure_substituted {source target : Nat} {lowered : core.Term}
    {indexed : Indexed.Term (source + 1)} (encodes : Encodes lowered indexed)
    (σ : Substitution source target) (sizes : Slice substitution.Size)
    (entries : MeasuredReplacements σ sizes) (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ size, substitution.measure_substituted lowered sizes = ok (.Ok size) ∧
      Measures size (indexed.substitute σ.lift) := by
  induction encodes with
  | literal value =>
      obtain ⟨size, measured, exactSize⟩ := literal_measures (arity := target + 1) value
      exact ⟨size, by simp only [substitution.measure_substituted, measured, bind_tc_ok], exactSize⟩
  | parameter index bound =>
      rcases Nat.eq_zero_or_pos index.val with position | positive
      · have zeroSlot : (⟨index.val, bound⟩ : Fin (source + 1)) = 0 := Fin.ext position
        have zeroBound : (0#usize).val < target + 1 := by scalar_tac
        obtain ⟨size, measured, exactSize⟩ := parameter_measures 0#usize zeroBound
          (by simp [WithinBudget, Term.measure, Term.measureWith, Indexed.Size.leaf,
            Term.encodingBytes, Term.encodingBytesWith])
        refine ⟨size, by simpa only [substitution.measure_substituted, position] using measured, ?_⟩
        have targetZero : (⟨(0#usize).val, zeroBound⟩ : Fin (target + 1)) = 0 := Fin.ext rfl
        simpa only [Term.substitute, zeroSlot, lift_zero, targetZero] using exactSize
      · let previous := index.val - 1
        have position : index.val = Nat.succ previous := by omega
        let slot : Fin source := ⟨previous, by omega⟩
        obtain ⟨size, fetched, exactSize⟩ := entries.entry slot
        obtain ⟨offset, subtracted, offsetValue⟩ := Aeneas.Std.WP.spec_imp_exists
          (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
        have previousValue : offset.val = previous := by scalar_tac
        refine ⟨size, ?_, ?_⟩
        · simp only [substitution.measure_substituted, position, subtracted, bind_tc_ok,
            core.slice.Slice.get, core.slice.index.Usize.get]
          change (do let size ← ok sizes.val[offset.val]?; match size with
            | none => ok (core.result.Result.Err substitution.Error.ReplacementCount)
            | some size => ok (.Ok size)) = ok (.Ok size)
          simp only [previousValue, show previous = slot.val from rfl, fetched, bind_tc_ok]
        · have successor : (⟨index.val, bound⟩ : Fin (source + 1)) = slot.succ :=
            Fin.ext position
          simpa only [Term.substitute, successor, lift_succ] using exactSize
  | conditional _ _ _ ihc ihy ihn =>
      obtain ⟨bc, byes, bn⟩ := branch_children budget
      obtain ⟨c, hc, mc⟩ := ihc bc
      obtain ⟨y, hy, my⟩ := ihy byes
      obtain ⟨n, hn, mn⟩ := ihn bn
      obtain ⟨size, measured, exactSize⟩ := branch_measures mc my mn budget
      exact ⟨size, by simp only [substitution.measure_substituted, hc, hy, hn, measured,
        bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch], exactSize⟩

private theorem replacements_loop {source target : Nat} (σ : Substitution source target)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ))) :
    ∃ output, substitution.measure_replacements_loop replacements
        (alloc.vec.Vec.with_capacity substitution.Size (Slice.len replacements)) 0#usize (.Ok ()) =
      ok output ∧ output.2 = .Ok () ∧ MeasuredReplacements σ (alloc.vec.Vec.deref output.1) := by
  unfold substitution.measure_replacements_loop
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (sizes, position, result) => result = .Ok () ∧
      sizes.val.length = position.val ∧ position.val ≤ source ∧
      ∀ slot : Fin source, slot.val < position.val → ∃ size,
        sizes.val[slot.val]? = some size ∧
          Measures size ((σ slot).substitute (fun index => .param index.succ)))
    (measure := fun (_, position, _) => source - position.val)
  · intro ⟨sizes, position, result⟩ ⟨resultOk, length, bound, prior⟩
    dsimp only
    rw [substitution.measure_replacements_loop.body]
    simp only [resultOk]
    by_cases more : position.val < source
    · have inBounds : position.val < replacements.length := by
        change position.val < replacements.val.length
        rw [entries.count]; exact more
      have running : position < Slice.len replacements := by simpa using inBounds
      let slot : Fin source := ⟨position.val, more⟩
      obtain ⟨replacement, fetched, _, encoded⟩ := entries.entry slot
      obtain ⟨actual, indexed, actualValue⟩ := WP.spec_imp_exists
        (Slice.index_usize_spec replacements position inBounds)
      have same : actual = replacement := by
        rw [actualValue]
        have fetch : replacements.val[position.val]? = some replacement := fetched
        simpa only [List.getElem?_eq_getElem inBounds, Option.some.injEq] using fetch
      have indexedReplacement : Slice.index_usize replacements position = ok replacement := by
        simpa only [same] using indexed
      obtain ⟨size, measured, exactSize⟩ := measure_shifted encoded (budgets slot)
      have room : sizes.val.length < Usize.max := by
        have capacity := replacements.property
        rw [entries.count] at capacity
        omega
      obtain ⟨nextSizes, pushed, appended⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec sizes size room)
      obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
      have nextLength : nextSizes.val.length = next.val := by
        rw [appended, List.length_append]
        simp only [List.length_cons, List.length_nil]
        scalar_tac
      simp only [if_pos running, core.result.Result.is_ok, bind_tc_ok, if_true,
        indexedReplacement, measured, pushed, advanced]
      refine ⟨⟨rfl, nextLength, by scalar_tac, ?_⟩, by scalar_tac⟩
      intro candidate visited
      by_cases old : candidate.val < position.val
      · obtain ⟨oldSize, oldFetch, oldMeasure⟩ := prior candidate old
        refine ⟨oldSize, ?_, oldMeasure⟩
        rw [appended, List.getElem?_append_left (by omega)]
        exact oldFetch
      · have sameSlot : candidate = slot := Fin.ext (by change candidate.val = position.val; scalar_tac)
        subst candidate
        refine ⟨size, ?_, exactSize⟩
        rw [appended, List.getElem?_append_right (by change sizes.val.length ≤ position.val; omega)]
        simp only [show slot.val - sizes.val.length = 0 by change position.val - sizes.val.length = 0; omega,
          List.getElem?_cons_zero]
    · have stopped : ¬ position < Slice.len replacements := by
        change ¬ position.val < replacements.val.length
        rw [entries.count]; exact more
      simp only [if_neg stopped, WP.spec_ok]
      refine ⟨trivial, ⟨?_, ?_⟩⟩
      · change sizes.val.length = source; omega
      · intro slot
        exact prior slot (by omega)
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · scalar_tac
    · intro slot impossible
      have : ¬ slot.val < (0#usize).val := by scalar_tac
      exact False.elim (this impossible)

theorem measure_replacements {source target : Nat} (σ : Substitution source target)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ))) :
    ∃ sizes, substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      MeasuredReplacements σ (alloc.vec.Vec.deref sizes) := by
  obtain ⟨⟨sizes, result⟩, loopRun, rfl, measured⟩ := replacements_loop σ replacements entries budgets
  refine ⟨sizes, ?_, measured⟩
  rw [substitution.measure_replacements, loopRun]
  rfl

/-- Both measurement passes succeed under the stated replacement and output budgets. -/
theorem preflight {source target : Nat} {lowered : core.Term}
    {indexed : Indexed.Term (source + 1)} (encodes : Encodes lowered indexed)
    (σ : Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ sizes size, substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      substitution.measure_substituted lowered (alloc.vec.Vec.deref sizes) = ok (.Ok size) ∧
      Measures size (indexed.substitute σ.lift) := by
  obtain ⟨sizes, measured, exactSizes⟩ := measure_replacements σ replacements entries budgets
  obtain ⟨size, output, exactOutput⟩ := measure_substituted encodes σ _ exactSizes budget
  exact ⟨sizes, size, measured, output, exactOutput⟩

/-- Preflight predicts the actual expanded tree and its canonical byte length. -/
theorem preflight_expansion {source target : Nat} {lowered : core.Term}
    {indexed : Indexed.Term (source + 1)} (encodes : Encodes lowered indexed)
    (σ : Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (targetBound : target ≤ 7)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ sizes size output,
      substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      substitution.measure_substituted lowered (alloc.vec.Vec.deref sizes) = ok (.Ok size) ∧
      substitution.expand lowered replacements = ok (.Ok output) ∧
      Encodes output (indexed.substitute σ.lift) ∧
      size.nodes.val = targetNodes output ∧ size.depth.val = targetDepth output ∧
      size.bytes.val = (targetCanonicalBytes output).length := by
  obtain ⟨sizes, size, measured, outputMeasured, exactSize⟩ :=
    preflight encodes σ replacements entries budgets budget
  obtain ⟨output, expanded, outputEncoding⟩ := expand_encodes encodes σ replacements entries
    (by scalar_tac)
  refine ⟨sizes, size, output, measured, outputMeasured, expanded, outputEncoding, ?_, ?_, ?_⟩
  · rw [exactSize.nodes, measure_nodes, outputEncoding.nodes_eq]
  · exact exactSize.depth.trans outputEncoding.depth_eq
  · exact exactSize.bytes.trans outputEncoding.encodingBytes_eq.symm

end Vav.SubstitutionPreflight

/-- info: 'Vav.SubstitutionPreflight.Measures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.Measures

/-- info: 'Vav.SubstitutionPreflight.WithinBudget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.WithinBudget

/-- info: 'Vav.SubstitutionPreflight.literal_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.literal_measures

/-- info: 'Vav.SubstitutionPreflight.parameter_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.parameter_measures

/-- info: 'Vav.SubstitutionPreflight.branch_measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.branch_measures

/-- info: 'Vav.SubstitutionPreflight.branch_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.branch_children

/-- info: 'Vav.SubstitutionPreflight.measure_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.measure_shifted

/-- info: 'Vav.SubstitutionPreflight.MeasuredReplacements' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.MeasuredReplacements

/-- info: 'Vav.SubstitutionPreflight.measure_substituted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.measure_substituted

/-- info: 'Vav.SubstitutionPreflight.measure_replacements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.measure_replacements

/-- info: 'Vav.SubstitutionPreflight.preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.preflight

/-- info: 'Vav.SubstitutionPreflight.preflight_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionPreflight.preflight_expansion

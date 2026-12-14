/-!
# operational verification: five-layer composition and bounded gate simulation

Mechanizes the H7/H8 operational verification architecture from `_Operational_Blueprint.lean`
on core Lean 4.31.0 (no Mathlib, zero `sorry`):

1. Five-layer never-underbill theorem composing:
   - Layer 1: store/summary representation invariant `Rep heap σ z`,
   - Layer 2: transactional store/summary update preservation across mutation/rollback,
   - Layer 3: checked arithmetic refinement (`quote C z = some w → specPoly C z ≤ w`),
   - Layer 4: actual entered-trace work domination (`traceWork ≤ specPoly C (specZ σ)`),
   - Layer 5: fail-atomic pre-charge ledger (`budget` decreases by `w` before execution; refusal
     leaves heap, summary, and ledger unchanged).
2. Multi-stage induction: total billed budget across an arbitrary sequence of stages always
   dominates cumulative actual work, and every refusal preserves state and budget.
3. Pattern A counted-IR simulation: if a concrete runtime simulates a bounded-step cost-IR
   evaluator (`steps_IR ≤ K_max`) with affine overhead (`steps_Rust ≤ c_fixed + c_scale * steps_IR`),
   every attempt (including zero-budget refusals) terminates within the uniform constant
   `c_fixed + c_scale * K_max`.
-/

namespace CostCircuits.Operational

/-! ## 1. Five-layer pre-commit metering composition -/

/-- Outcome of a metered stage attempt. -/
inductive StageOutcome (Heap : Type) where
  | refused (heap' : Heap)
  | committed (heap' : Heap) (actualWork : Nat) (charged : Nat)

/-- Five-layer runtime contract sharing one concrete representation relation `Rep`. -/
structure FiveLayerRuntime (Heap Store Summary Circuit : Type) where
  specZ : Store → Summary
  Rep : Heap → Store → Summary → Prop
  rep_determines_z : ∀ h σ z, Rep h σ z → z = specZ σ
  readSummary : Heap → Summary
  read_sound : ∀ h σ z, Rep h σ z → readSummary h = z
  specPoly : Circuit → Summary → Nat
  checkedQuote : Circuit → Summary → Option Nat
  arith_sound : ∀ C z w, checkedQuote C z = some w → specPoly C z ≤ w
  /-- Underlying stage transition from `(h, C)` producing `(h', actualWork)` once entered. -/
  execStage : Heap → Circuit → Heap × Nat
  /-- Store & summary invariant preservation + work domination for every entered stage. -/
  exec_preserves_and_dominates :
    ∀ h σ z C, Rep h σ z →
      let res := execStage h C
      (∃ σ', Rep res.1 σ' (specZ σ')) ∧ res.2 ≤ specPoly C (specZ σ)

/-- Fail-atomic metered gate: reads `z`, runs `checkedQuote`, checks `w ≤ budget`,
and only enters `execStage` if the quote succeeds and fits in `budget`. -/
def runStage {Heap Store Summary Circuit : Type}
    (rt : FiveLayerRuntime Heap Store Summary Circuit)
    (h : Heap) (budget : Nat) (C : Circuit) : StageOutcome Heap × Nat :=
  let z := rt.readSummary h
  match rt.checkedQuote C z with
  | none => (.refused h, budget)
  | some w =>
    if w ≤ budget then
      let (h', actual) := rt.execStage h C
      (.committed h' actual w, budget - w)
    else
      (.refused h, budget)

/-- Single-stage five-layer soundness theorem:
- On refusal: heap and budget are completely unchanged and `Rep` still holds.
- On commit: `actualWork ≤ charged ≤ budget`, remaining budget is `budget - charged`,
  and the post-state preserves `Rep`! -/
theorem five_layer_stage_sound {Heap Store Summary Circuit : Type}
    (rt : FiveLayerRuntime Heap Store Summary Circuit)
    {h : Heap} {σ : Store} {z : Summary} (hrep : rt.Rep h σ z)
    (budget : Nat) (C : Circuit) :
    match runStage rt h budget C with
    | (.refused h', budget') =>
      h' = h ∧ budget' = budget ∧ rt.Rep h' σ z
    | (.committed h' actual charged, budget') =>
      actual ≤ charged ∧
      charged ≤ budget ∧
      budget' + charged = budget ∧
      ∃ σ', rt.Rep h' σ' (rt.specZ σ') := by
  have hz_read : rt.readSummary h = z := rt.read_sound h σ z hrep
  have hz_spec : z = rt.specZ σ := rt.rep_determines_z h σ z hrep
  simp only [runStage, hz_read]
  cases hq : rt.checkedQuote C z with
  | none =>
    simp [hrep]
  | some w =>
    by_cases hfit : w ≤ budget
    · have harith : rt.specPoly C z ≤ w := rt.arith_sound C z w hq
      have hexec := rt.exec_preserves_and_dominates h σ z C hrep
      rw [← hz_spec] at hexec
      simp only [hfit, ↓reduceIte]
      exact ⟨Nat.le_trans hexec.2 harith, trivial, by omega, hexec.1⟩
    · simp [hfit, hrep]

/-- Run a sequence of stages, accumulating `(totalActual, totalCharged, finalHeap, finalBudget)`. -/
def runPlan {Heap Store Summary Circuit : Type}
    (rt : FiveLayerRuntime Heap Store Summary Circuit)
    (h : Heap) (budget : Nat) : List Circuit → Heap × Nat × Nat × Nat
  | [] => (h, budget, 0, 0)
  | C :: rest =>
    match runStage rt h budget C with
    | (.refused h', budget') => (h', budget', 0, 0)
    | (.committed h' actual charged, budget') =>
      let (hf, bf, actRest, chgRest) := runPlan rt h' budget' rest
      (hf, bf, actual + actRest, charged + chgRest)

/-- Multi-stage never-underbill theorem: across ANY sequence of circuits `plan`,
cumulative actual work never exceeds cumulative charged budget, charged budget plus
remaining budget equals initial budget, and `Rep` is preserved at exit (whether stopped
by refusal or completed). -/
theorem five_layer_plan_never_underbills {Heap Store Summary Circuit : Type}
    (rt : FiveLayerRuntime Heap Store Summary Circuit)
    (plan : List Circuit) :
    ∀ h σ z budget, rt.Rep h σ z →
      let (hf, bf, totalActual, totalCharged) := runPlan rt h budget plan
      totalActual ≤ totalCharged ∧
      bf + totalCharged = budget ∧
      ∃ σ', rt.Rep hf σ' (rt.specZ σ') := by
  induction plan with
  | nil =>
    intro h σ z budget hrep
    have hz := rt.rep_determines_z h σ z hrep
    subst hz
    exact ⟨Nat.le_refl 0, by omega, ⟨σ, hrep⟩⟩
  | cons C rest ih =>
    intro h σ z budget hrep
    have hstage := five_layer_stage_sound rt hrep budget C
    simp only [runPlan]
    cases hr : runStage rt h budget C with
    | mk outcome budget' =>
      rw [hr] at hstage
      cases outcome with
      | refused h' =>
        dsimp only
        rcases hstage with ⟨rfl, rfl, hrep'⟩
        have hz := rt.rep_determines_z h' σ z hrep'
        subst hz
        exact ⟨Nat.le_refl 0, by omega, ⟨σ, hrep'⟩⟩
      | committed h' actual charged =>
        dsimp only
        rcases hstage with ⟨hact, hfit, hbal, ⟨σ', hrep'⟩⟩
        have htail := ih h' σ' (rt.specZ σ') budget' hrep'
        cases hrun : runPlan rt h' budget' rest with
        | mk hf rest1 =>
          rcases rest1 with ⟨bf, actRest, chgRest⟩
          rw [hrun] at htail
          dsimp only at htail ⊢
          rcases htail with ⟨hactRest, hbalRest, hrepEnd⟩
          exact ⟨by omega, by omega, hrepEnd⟩

/-! ## 2. Pattern A: counted cost-IR simulation and uniform constant gate bound -/

/-- A counted cost-IR evaluator returning `(result, steps)` with a uniform constant cap `K_max`. -/
structure CountedGateIR (Input Output : Type) where
  eval : Input → Output × Nat
  kMax : Nat
  step_bound : ∀ x, (eval x).2 ≤ kMax

/-- Concrete runtime simulation of a `CountedGateIR`: same observable result and affine step bound
`steps_concrete ≤ cFixed + cScale * steps_IR` across ALL inputs (including zero-budget refusals). -/
structure ConcreteGateSim {Input Output : Type} (ir : CountedGateIR Input Output) where
  runConcrete : Input → Output × Nat
  cFixed : Nat
  cScale : Nat
  result_refines : ∀ x, (runConcrete x).1 = (ir.eval x).1
  cost_refines : ∀ x, (runConcrete x).2 ≤ cFixed + cScale * (ir.eval x).2

/-- Pattern A composition theorem: concrete gate runtime matches IR outputs and terminates
within the uniform constant `cFixed + cScale * ir.kMax` independent of store or program size. -/
theorem pattern_a_uniform_gate_bound {Input Output : Type}
    {ir : CountedGateIR Input Output} (sim : ConcreteGateSim ir) (x : Input) :
    (sim.runConcrete x).1 = (ir.eval x).1 ∧
    (sim.runConcrete x).2 ≤ sim.cFixed + sim.cScale * ir.kMax := by
  refine ⟨sim.result_refines x, ?_⟩
  have h1 := sim.cost_refines x
  have h2 := Nat.mul_le_mul_left sim.cScale (ir.step_bound x)
  omega

end CostCircuits.Operational

import MinervaOrder.PetriHybrid
import MinervaOrder.PetriRelaxationArrival

/-!
# Bounded relaxation as an admissible hybrid instance

The closed unit interval constrains content, drive, and gain. The exact
propagator supplies every intermediate state. The reference map retains each
intervention and delay occurrence, including first-arrival observations.
-/

namespace MinervaOrder.PetriNet.Hybrid.Relaxation

open scoped NNReal
open TimedRelaxation (Physical)

inductive Intervention
  | drive
  | gain

def Intervention.reference : Intervention → TimedRelaxation.Action
  | .drive => .drive
  | .gain => .gain

def net : Net Samples.Place Intervention where
  pre p a := TimedRelaxation.net.pre p a.reference
  post p a := TimedRelaxation.net.post p a.reference
  initial := Samples.net.initial

def Valid (x : Physical) : Prop :=
  x.content ∈ Set.Icc 0 1 ∧ x.drive ∈ Set.Icc 0 1 ∧ x.gain ∈ Set.Icc 0 1

noncomputable def model : Model Samples.Place Intervention Physical where
  net := net
  valid _ x := Valid x
  guard _ _ _ := True
  reset m x a := some (TimedRelaxation.update m x a.reference)
  evolve _ time x := { x with content := MinervaOrder.Relaxation.evolve x.drive time x.content }
  evolve_zero _ _ := by simp
  evolve_add _ u v x := by
    simp only [NNReal.coe_add]
    rw [add_comm (u : ℝ) (v : ℝ)]
    rw [MinervaOrder.Relaxation.evolve_add]
  canFlow _ _ := True

theorem reset_valid (m : Samples.Place → ℕ) (x : Physical) (valid : Valid x)
    (a : Intervention) : Valid (TimedRelaxation.update m x a.reference) := by
  cases a with
  | drive => exact ⟨valid.1, ⟨by norm_num [TimedRelaxation.update, Intervention.reference], le_rfl⟩, valid.2.2⟩
  | gain => exact ⟨valid.1, valid.2.1, ⟨by norm_num [TimedRelaxation.update, Intervention.reference], by norm_num [TimedRelaxation.update, Intervention.reference]⟩⟩

theorem segment (m : Samples.Place → ℕ) (duration : ℝ≥0) (x : Physical)
    (valid : Valid x) : model.Segment m duration x (model.evolve m duration x) := by
  refine ⟨rfl, ?_, fun _ _ => trivial⟩
  intro time _
  exact ⟨MinervaOrder.Relaxation.evolve_mem_Icc _ _ _ _ time valid.2.1 valid.1,
    valid.2.1, valid.2.2⟩

def reference : Label Intervention → TimedRelaxation.PositiveAction
  | .action .drive => .drive
  | .action .gain => .gain
  | .delay duration => .flow duration

theorem reference_elapsed (label : Label Intervention) :
    (reference label).elapsed = label.elapsed := by
  cases label with
  | action a => cases a <;> rfl
  | delay _ => rfl

theorem reference_step_iff (s t : model.State) (label : Label Intervention) :
    model.system.step s label t ↔ TimedRelaxation.positive.step s.val (reference label) t.val := by
  cases label with
  | action a =>
    have label : (reference (.action a)).reference = a.reference := by cases a <;> rfl
    change model.Action s a t ↔ (coupled TimedRelaxation.net TimedRelaxation.update).step
      s.val (reference (.action a)).reference t.val
    rw [label]
    constructor
    · rintro ⟨⟨enabled, marking⟩, _, reset⟩
      exact ⟨enabled, Prod.ext marking (Option.some.inj reset).symm⟩
    · rintro ⟨enabled, target⟩
      exact ⟨⟨enabled, congrArg Prod.fst target⟩, trivial,
        congrArg some (congrArg Prod.snd target).symm⟩
  | delay duration =>
    constructor
    · rintro ⟨marking, seg⟩
      have flow := TimedRelaxation.flow_step s.val.1 s.val.2 duration.val
      have target : t.val = (s.val.1, model.evolve s.val.1 duration.val s.val.2) :=
        Prod.ext marking seg.endpoint
      change (coupled TimedRelaxation.net TimedRelaxation.update).step
        s.val (.flow duration.val) t.val
      rw [target]
      exact flow
    · rintro ⟨enabled, target⟩
      have marking : t.val.1 = s.val.1 := by
        rw [target]
        funext p
        simp [fire, TimedRelaxation.net, TimedRelaxation.kind, Samples.net,
          TimedRelaxation.PositiveAction.reference, reference]
      refine ⟨marking, ?_⟩
      have endpoint : t.val.2 = model.evolve s.val.1 duration.val s.val.2 := congrArg Prod.snd target
      rw [endpoint]
      exact segment s.val.1 duration.val s.val.2 s.property

theorem reference_valid {s t : (Samples.Place → ℕ) × Physical}
    (label : Label Intervention) (valid : Valid s.2)
    (step : TimedRelaxation.positive.step s (reference label) t) : Valid t.2 := by
  obtain ⟨_, rfl⟩ := step
  cases label with
  | action a =>
    cases a with
    | drive => exact reset_valid s.1 s.2 valid .drive
    | gain => exact reset_valid s.1 s.2 valid .gain
  | delay duration => exact (segment s.1 duration.val s.2 valid).target model

theorem reference_path_iff (w : List (Label Intervention)) (s t : model.State) :
    model.system.Path w s t ↔ TimedRelaxation.positive.Path (w.map reference) s.val t.val := by
  constructor
  · intro path
    induction path with
    | nil s => exact .nil _
    | cons step _ ih => exact .cons ((reference_step_iff ..).mp step) ih
  · intro path
    induction w generalizing s with
    | nil =>
      have eq := (Spine.LTS.Path.nil_iff _).mp path
      have eq' : s = t := Subtype.ext eq
      exact eq' ▸ .nil s
    | cons a w ih =>
      obtain ⟨q, step, tail⟩ := (Spine.LTS.Path.cons_iff _).mp path
      let middle : model.State := ⟨q, reference_valid a s.property step⟩
      exact .cons ((reference_step_iff s middle a).mpr step) (ih middle tail)

theorem reference_arrival {w : List (Label Intervention)} {s t : model.State}
    (path : model.system.Path w s t) (start horizon : ℝ≥0)
    (clock : start + (w.map Label.elapsed).sum = horizon)
    (before : ∀ prior a suffix, w = prior ++ a :: suffix →
      start + (prior.map Label.elapsed).sum < horizon) :
    TimedRelaxation.Arrival start horizon (w.map reference) s.val t.val := by
  refine ⟨(reference_path_iff w s t).mp path, ?_, ?_⟩
  · simpa [TimedRelaxation.elapsed, List.map_map, Function.comp_def, reference_elapsed] using clock
  · intro prior a suffix eq
    obtain ⟨u, v, rfl, rfl, rest⟩ := List.map_eq_append_iff.mp eq
    cases v with
    | nil => simp at rest
    | cons b v =>
      exact (by simpa [TimedRelaxation.elapsed, List.map_map, Function.comp_def, reference_elapsed] using before u b v rfl)

end MinervaOrder.PetriNet.Hybrid.Relaxation

/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reset_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reset_valid
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.segment
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reference_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reference_elapsed
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reference_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reference_step_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reference_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reference_valid
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reference_path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reference_path_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.reference_arrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.reference_arrival
/-- info: 'MinervaOrder.PetriNet.Hybrid.Relaxation.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Relaxation.model

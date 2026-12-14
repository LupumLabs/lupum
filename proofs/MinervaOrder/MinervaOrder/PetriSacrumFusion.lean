import MinervaOrder.PetriHybridAffine
import MinervaOrder.PetriSteps

/-!
# A controller and plant with one shared interface

The controller's private availability and the shared permit/acknowledgement
carry one token together. Component views retain every interface event;
reconstruction requires both views to check their projected resources.
-/

namespace MinervaOrder.PetriNet.Samples.Fusion

open Hybrid
open scoped NNReal

inductive SharedPlace | permit | acknowledgement
  deriving DecidableEq

inductive Place | available | shared (name : SharedPlace)
  deriving DecidableEq

inductive ControllerAction | grant | acknowledge
  deriving DecidableEq

inductive Action | controller (command : ControllerAction) | reset
  deriving DecidableEq

def privateNet : Net Unit Action where
  pre _
    | .controller .grant => 1
    | _ => 0
  post _
    | .controller .acknowledge => 1
    | _ => 0
  initial _ := 1

def interfaceNet : Net SharedPlace Action where
  pre
    | .permit, .reset => 1
    | .acknowledgement, .controller .acknowledge => 1
    | _, _ => 0
  post
    | .permit, .controller .grant => 1
    | .acknowledgement, .reset => 1
    | _, _ => 0
  initial _ := 0

def assemble (owned : Unit → ℕ) (shared : SharedPlace → ℕ) : Place → ℕ
  | .available => owned ()
  | .shared p => shared p

def privateView (m : Place → ℕ) : Unit → ℕ := fun _ => m .available
def interfaceView (m : Place → ℕ) : SharedPlace → ℕ := fun p => m (.shared p)

def net : Net Place Action where
  pre p a := assemble (fun u => privateNet.pre u a) (fun s => interfaceNet.pre s a) p
  post p a := assemble (fun u => privateNet.post u a) (fun s => interfaceNet.post s a) p
  initial := assemble privateNet.initial interfaceNet.initial

theorem assemble_views (m : Place → ℕ) : assemble (privateView m) (interfaceView m) = m := by
  funext p
  cases p <;> rfl

theorem enabled_iff (m : Place → ℕ) (a : Action) :
    Enabled net m a ↔ Enabled privateNet (privateView m) a ∧
      Enabled interfaceNet (interfaceView m) a := by
  constructor
  · intro enabled
    exact ⟨fun _ => enabled .available, fun p => enabled (.shared p)⟩
  · rintro ⟨owned, shared⟩ p
    cases p with
    | available => exact owned ()
    | shared p => exact shared p

theorem runs_project {m n : Place → ℕ} {w : List Action} (run : Runs net m w n) :
    Runs privateNet (privateView m) w (privateView n) ∧
      Runs interfaceNet (interfaceView m) w (interfaceView n) := by
  induction run with
  | nil m => exact ⟨.nil _, .nil _⟩
  | cons a enabled tail ih =>
    exact ⟨.cons a ((enabled_iff _ _).mp enabled).1 ih.1,
      .cons a ((enabled_iff _ _).mp enabled).2 ih.2⟩

/-- The shared event sequence synchronizes the two open views. -/
theorem runs_assemble {p q : Unit → ℕ} {s t : SharedPlace → ℕ} {w : List Action}
    (owned : Runs privateNet p w q) (shared : Runs interfaceNet s w t) :
    Runs net (assemble p s) w (assemble q t) := by
  induction owned generalizing s with
  | nil p => cases shared; exact .nil _
  | @cons p w q a enabled tail ih =>
    cases shared with
    | cons _ available rest =>
      have joint : Enabled net (assemble p s) a := by
        intro place
        cases place with
        | available => exact enabled ()
        | shared place => exact available place
      apply Runs.cons a joint
      have firing : fire net (assemble p s) a joint =
          assemble (fire privateNet p a enabled) (fire interfaceNet s a available) := by
        funext place
        cases place <;> rfl
      rw [firing]
      exact ih rest

theorem runs_iff (m n : Place → ℕ) (w : List Action) :
    Runs net m w n ↔ Runs privateNet (privateView m) w (privateView n) ∧
      Runs interfaceNet (interfaceView m) w (interfaceView n) := by
  refine ⟨runs_project, ?_⟩
  rintro ⟨owned, shared⟩
  simpa only [assemble_views] using runs_assemble owned shared

def resources (m : Place → ℕ) : ℕ :=
  m .available + m (.shared .permit) + m (.shared .acknowledgement)

theorem fire_resources (m : Place → ℕ) (a : Action) (enabled : Enabled net m a) :
    resources (fire net m a enabled) = resources m := by
  have available := enabled .available
  have permit := enabled (.shared .permit)
  have acknowledgement := enabled (.shared .acknowledgement)
  cases a with
  | controller command => cases command <;>
      simp_all [resources, fire, net, assemble, privateNet, interfaceNet] <;> omega
  | reset => simp_all [resources, fire, net, assemble, privateNet, interfaceNet]; omega

theorem runs_resources {m n : Place → ℕ} {w : List Action} (run : Runs net m w n) :
    resources n = resources m := by
  induction run with
  | nil => rfl
  | cons a enabled tail ih => exact ih.trans (fire_resources _ a enabled)

theorem reachable_resources {m : Place → ℕ} (reachable : Reachable net m) : resources m = 1 := by
  obtain ⟨_, run⟩ := reachable
  exact runs_resources run

theorem safe : Safe net := by
  intro m reachable p
  have conserved := reachable_resources reachable
  cases p with
  | available => unfold resources at conserved; omega
  | shared p => cases p <;> unfold resources at conserved <;> omega

theorem no_joint_reservation (m : Place → ℕ) (conserved : resources m = 1) (a b : Action) :
    ¬JointlyEnabled net m a b := by
  intro joint
  have available := joint .available
  have permit := joint (.shared .permit)
  have acknowledgement := joint (.shared .acknowledgement)
  have demand (action : Action) :
      net.pre .available action + net.pre (.shared .permit) action +
        net.pre (.shared .acknowledgement) action = 1 := by
    cases action with
    | controller command => cases command <;> rfl
    | reset => rfl
  have := demand a
  have := demand b
  unfold resources at conserved
  omega

noncomputable def model : Model Place Action ℝ :=
  { Affine.profile net with
    valid := fun m x => resources m = 1 ∧ x ∈ Set.Icc 0 1
    guard := fun _ x a => match a with
      | .controller _ => True
      | .reset => x = 1
    reset := fun _ x a => match a with
      | .controller _ => some x
      | .reset => some 0 }

theorem segment_iff (m : Place → ℕ) (duration : ℝ≥0) (x y : ℝ) :
    model.Segment m duration x y ↔
      resources m = 1 ∧ y = x + duration ∧ 0 ≤ x ∧ x + duration ≤ 1 := by
  constructor
  · intro segment
    exact ⟨(segment.source model).1, segment.endpoint, (segment.source model).2.1,
      (segment.valid duration le_rfl).2.2⟩
  · rintro ⟨conserved, endpoint, lower, upper⟩
    have segment := (Affine.profile_segment_iff net m duration x y).mpr ⟨endpoint, lower, upper⟩
    exact ⟨segment.endpoint, fun time bound => ⟨conserved, segment.valid time bound⟩,
      segment.canFlow⟩

theorem controller_frame {s t : model.State} {command : ControllerAction}
    (step : model.Action s (.controller command) t) : t.val.2 = s.val.2 :=
  (Option.some.inj step.2.2).symm

theorem reset_spec {s t : model.State} (step : model.Action s .reset t) :
    1 ≤ s.val.1 (.shared .permit) ∧ s.val.2 = 1 ∧ t.val.2 = 0 ∧
      t.val.1 .available = s.val.1 .available := by
  obtain ⟨⟨enabled, marking⟩, contact, reset⟩ := step
  refine ⟨enabled (.shared .permit), contact, (Option.some.inj reset).symm, ?_⟩
  rw [marking]
  rfl

theorem no_delay_at_contact (s : model.State) (contact : s.val.2 = 1)
    (duration : PositiveDuration) (t : model.State) :
    ¬model.system.step s (.delay duration) t := by
  intro step
  have urgent := step.2.canFlow 0 duration.property
  change s.val.2 + (0 : ℝ≥0) < 1 at urgent
  simp [contact] at urgent

theorem path_views {s t : model.State} {w : List (Label Action)}
    (path : model.system.Path w s t) :
    Runs privateNet (privateView s.val.1) (w.filterMap Label.action?) (privateView t.val.1) ∧
      Runs interfaceNet (interfaceView s.val.1) (w.filterMap Label.action?)
        (interfaceView t.val.1) :=
  runs_project (model.path_projects path)

def marking (place : Place) : Place → ℕ := fun p => if p = place then 1 else 0

theorem marking_resources (place : Place) : resources (marking place) = 1 := by
  cases place with
  | available => decide
  | shared place => cases place <;> decide

def state (place : Place) (content : ℝ) (valid : content ∈ Set.Icc 0 1) : model.State :=
  ⟨(marking place, content), marking_resources place, valid⟩

def start : model.State := state .available 0 (by constructor <;> norm_num)
def permitted : model.State := state (.shared .permit) 0 (by constructor <;> norm_num)
def contact : model.State := state (.shared .permit) 1 (by constructor <;> norm_num)
def acknowledged : model.State := state (.shared .acknowledgement) 0 (by constructor <;> norm_num)

def one : PositiveDuration := ⟨1, by norm_num⟩

theorem start_marking : start.val.1 = net.initial := by
  funext p
  cases p with
  | available => rfl
  | shared p => cases p <;> rfl

theorem grant_step : model.Action start (.controller .grant) permitted := by
  refine ⟨⟨?_, ?_⟩, trivial, rfl⟩
  · intro p
    cases p with
    | available => decide
    | shared p => cases p <;> decide
  · funext p
    cases p with
    | available => rfl
    | shared p => cases p <;> rfl

theorem flow_step : model.system.step permitted (.delay one) contact := by
  refine ⟨rfl, (segment_iff _ _ _ _).mpr ?_⟩
  exact ⟨marking_resources _, by norm_num [permitted, contact, state, one]⟩

theorem reset_step : model.Action contact .reset acknowledged := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro p
    cases p with
    | available => decide
    | shared p => cases p <;> decide
  · funext p
    cases p with
    | available => rfl
    | shared p => cases p <;> rfl

theorem acknowledge_step : model.Action acknowledged (.controller .acknowledge) start := by
  refine ⟨⟨?_, ?_⟩, trivial, rfl⟩
  · intro p
    cases p with
    | available => decide
    | shared p => cases p <;> decide
  · funext p
    cases p with
    | available => rfl
    | shared p => cases p <;> rfl

def cycle : List (Label Action) :=
  [.action (.controller .grant), .delay one, .action .reset, .action (.controller .acknowledge)]

theorem cycle_path : model.system.Path cycle start start :=
  .cons grant_step (.cons flow_step (.cons reset_step (.cons acknowledge_step (.nil _))))

theorem cycle_elapsed : (cycle.map Label.elapsed).sum = 1 := by
  norm_num [cycle, Label.elapsed, one]

theorem cycles_path (count : ℕ) :
    model.system.Path (List.replicate count cycle).flatten start start := by
  induction count with
  | zero => exact .nil _
  | succ count ih =>
    simpa only [List.replicate_succ, List.flatten_cons] using cycle_path.append ih

theorem start_not_terminal : ¬model.system.Terminal start := by
  intro terminal
  exact terminal (.action (.controller .grant)) permitted grant_step

theorem early_reset_refused (t : model.State) : ¬model.Action permitted .reset t := by
  intro step
  have impossible := (reset_spec step).2.1
  norm_num [permitted, state] at impossible

theorem missing_permit_refused (t : model.State) :
    ¬model.Action (state .available 1 (by constructor <;> norm_num)) .reset t := by
  intro step
  have impossible := (reset_spec step).1
  change 1 ≤ 0 at impossible
  omega

/-- Erasing the plant's event loses the acknowledgement needed by the controller. -/
theorem reset_event_required :
    ¬Legal net [.controller .grant, .controller .acknowledge] := by
  rintro ⟨_, run⟩
  cases run with
  | cons _ granted rest =>
    cases rest with
    | cons _ enabled _ =>
      have impossible := enabled (.shared .acknowledgement)
      norm_num [fire, net, assemble, privateNet, interfaceNet] at impossible

theorem private_view_insufficient : Legal privateNet [.reset] ∧ ¬Legal net [.reset] := by
  constructor
  · exact ⟨_, .cons Action.reset (fun _ => Nat.zero_le _) (.nil _)⟩
  · rintro ⟨_, run⟩
    cases run with
    | cons _ enabled _ =>
      have impossible := enabled (.shared .permit)
      change 1 ≤ 0 at impossible
      omega

theorem interface_view_insufficient :
    Legal interfaceNet [.controller .grant, .controller .grant] ∧
      ¬Legal net [.controller .grant, .controller .grant] := by
  constructor
  · have enabled (m : SharedPlace → ℕ) : Enabled interfaceNet m (.controller .grant) := by
      intro p
      cases p <;> exact Nat.zero_le _
    exact ⟨_, .cons _ (enabled _) (.cons _ (enabled _) (.nil _))⟩
  · rintro ⟨_, run⟩
    cases run with
    | cons _ first rest =>
      cases rest with
      | cons _ enabled _ =>
        have impossible := enabled .available
        change 1 ≤ 0 at impossible
        omega

end MinervaOrder.PetriNet.Samples.Fusion

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.assemble_views' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.assemble_views

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.enabled_iff

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.runs_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.runs_project

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.runs_assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.runs_assemble

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.runs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.runs_iff

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.fire_resources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.fire_resources

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.runs_resources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.runs_resources

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.reachable_resources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.reachable_resources

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.safe

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.no_joint_reservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.no_joint_reservation

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.segment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.segment_iff

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.controller_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.controller_frame

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.reset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.reset_spec

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.no_delay_at_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.no_delay_at_contact

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.path_views' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.path_views

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.marking_resources' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.marking_resources

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.start_marking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.start_marking

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.grant_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.grant_step

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.flow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.flow_step

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.reset_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.reset_step

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.acknowledge_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.acknowledge_step

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.cycle_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.cycle_path

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.cycle_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.cycle_elapsed

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.cycles_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.cycles_path

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.start_not_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.start_not_terminal

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.early_reset_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.early_reset_refused

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.missing_permit_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.missing_permit_refused

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.reset_event_required' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.reset_event_required

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.model

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.private_view_insufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.private_view_insufficient

/-- info: 'MinervaOrder.PetriNet.Samples.Fusion.interface_view_insufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Fusion.interface_view_insufficient

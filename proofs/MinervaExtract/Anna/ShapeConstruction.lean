import Anna.ContainerWidths
import Anna.KeyChecks
import Anna.ShapeLimits
import Anna.Writers

/-! Construction histories record successful calls with the projections
    actually stored in each node. Children may be shared. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind anna.shape_summary Anna.Spellings
open Anna.ShapeLimits Anna.ShapeSummary

namespace Anna.ShapeConstruction

variable {S F : Type}

structure Cache (S : Type) where
  cost : S → Cost
  width : S → Width

def label (k : Str) := KeyChecks.RustStr k ∧ assert_plain k = ok ()

def labels (src : Source S F) : Kind S F → Prop
  | .Name keys => ∀ k ∈ keys.val, label k
  | .Record fs => (∀ f ∈ fs.val, label (src.key f)) ∧
      fs.val.Pairwise (fun f g => distinct (src.key f) (src.key g) = ok ()) ∧
      fs.val.length ≤ Routes.sliceMax.val
  | _ => True

def charged (src : Source S F) (c : Cache S) (k : Kind S F) (out : Cost) : Prop :=
  match k with
  | .Nullable v => (c.cost v).wrap = ok out
  | .List _ v => (c.cost v).container = ok out
  | .Record fs => ∃ acc, extend false anna.shape_summary.Limits.LEAF
      (fs.val.map fun f => c.cost (src.field f)) = ok acc ∧ acc.container = ok out
  | .AnyOf vs => ∃ start acc, anna.shape_summary.Limits.alternatives = ok start ∧
      extend true start (vs.val.map c.cost) = ok acc ∧ acc.wrap = ok out
  | _ => out = anna.shape_summary.Limits.LEAF

def measure (src : Source S F) (c : Cache S) : Kind S F → Result Width
  | .Text n => Width.text n
  | .Hex n => Width.quoted n
  | .Bool => ok Width.BOOL
  | .Count | .Int => ok Width.INTEGER
  | .Name keys => names keys.val
  | .Nullable v => (c.width v).nullable
  | .AnyOf vs => alternatives c.width vs.val
  | .List n v => (c.width v).list n
  | .Record fs => record src c.width fs.val

inductive Made (src : Source S F) (c : Cache S) : S → Prop
  | node {s : S} {k : Kind S F} {o : Opening S}
      (shape : src.kind s = k) (spec : src.writes s = Values src k)
      (keys : labels src k) (budget : charged src c k (c.cost s))
      (stored : k.opening = ok o) (fold : opening src.cached o = ok (src.cached s))
      (size : measure src c k = ok (c.width s))
      (children : ∀ v, Child src k v → Made src c v) : Made src c s

variable {src : Source S F} {c : Cache S} {s : S} {k : Kind S F}

def Unique (src : Source S F) : Kind S F → Prop
  | .Record fs => (fs.val.map fun f => raw (src.key f)).Nodup
  | _ => True

/-- A field occupies nonzero space, so the Rust slice has room
    in its index type for the empty suffix. -/
theorem field_bound (made : Made src c s) {fs : Slice F} (record : src.kind s = .Record fs) :
    fs.val.length ≤ Routes.sliceMax.val := by
  cases made with
  | node shape _ labels =>
    rw [← shape, record] at labels
    exact labels.2.2

/-- info: 'Anna.ShapeConstruction.field_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms field_bound

private theorem keys_checked (h : labels src k) : Writers.Plain src k ∧ Unique src k := by
  have check (n : Str) (good : label n) : Alternatives.Plain n :=
    ((KeyChecks.check_name n good.1).accepted good.2).1
  cases k with
  | Name keys => exact ⟨fun _ mem => check _ (h _ mem), trivial⟩
  | Record fs => exact ⟨fun _ mem => check _ (h.1 _ mem), (KeyChecks.unique _ _).mp h.2.1⟩
  | _ => exact ⟨trivial, trivial⟩

structure Budget (src : Source S F) (c : Cache S) (k : Kind S F) (out : Cost) : Prop where
  valid : Valid out
  here : Writers.level k ≤ out.depth.val
  below : ∀ v, Child src k v →
    (c.cost v).depth.val + Writers.level k ≤ out.depth.val ∧
      (c.cost v).wrappers.val < out.wrappers.val
  nonempty : ∀ vs, k = .AnyOf vs → vs.val ≠ []

private theorem cost_checked {out : Cost} (run : charged src c k out)
    (each : ∀ v, Child src k v → Valid (c.cost v)) : Budget src c k out := by
  obtain ⟨init, leaf_ok, start, empty_ok⟩ := initial
  cases k with
  | Text | Hex | Bool | Count | Int | Name =>
    all_goals
      change out = _ at run
      rw [run, init]
      exact ⟨leaf_ok, Nat.zero_le _, by simp [Child], by simp⟩
  | Nullable v =>
    have step := ((wrap_exact (each v rfl).toBounded).accepted run).2
    refine ⟨step.valid, Nat.zero_le _, ?_, by simp⟩
    rintro _ rfl
    simp [Writers.level, step.depth, step.wrappers]
  | List n v =>
    have step := ((container_exact (each v rfl).toBounded).accepted run).2
    refine ⟨step.valid, by simp [Writers.level, step.depth], ?_, by simp⟩
    rintro _ rfl
    simp [Writers.level, step.depth, step.wrappers]
  | Record fs =>
    obtain ⟨acc, combined, finish⟩ := run
    rw [init] at combined
    have children : ∀ cost ∈ fs.val.map (fun f => c.cost (src.field f)), Valid cost := by
      intro _ mem
      obtain ⟨f, h, rfl⟩ := List.mem_map.mp mem
      exact each _ ⟨f, h, rfl⟩
    have folded := ((extend_exact false leaf_ok.toBounded children).accepted combined).2
    have step := ((container_exact folded.bounded).accepted finish).2
    refine ⟨step.valid, by simp [Writers.level, step.depth], ?_, by simp⟩
    rintro _ ⟨f, h, rfl⟩
    have mem := List.mem_map_of_mem (f := fun g => c.cost (src.field g)) h
    have d := height_mem (fun x => x.depth.val) mem
    have w := height_mem (fun x => x.wrappers.val) mem
    rw [step.depth, step.wrappers, folded.depth, folded.wrappers, Writers.level]
    omega
  | AnyOf vs =>
    obtain ⟨init, acc, begin_, combined, finish⟩ := run
    rw [start] at begin_
    cases begin_
    have children : ∀ cost ∈ vs.val.map c.cost, Valid cost := by
      intro _ mem
      obtain ⟨v, h, rfl⟩ := List.mem_map.mp mem
      exact each _ h
    have folded := ((extend_exact true empty_ok children).accepted combined).2
    obtain ⟨room, step⟩ := (wrap_exact folded.bounded).accepted finish
    refine ⟨step.valid, Nat.zero_le _, ?_, ?_⟩
    · intro v h
      have mem := List.mem_map_of_mem (f := c.cost) h
      have d := height_mem (fun x => x.depth.val) mem
      have w := height_mem (fun x => x.wrappers.val) mem
      simp only [step.depth, step.wrappers, folded.depth, folded.wrappers, Writers.level]
      omega
    · intro _ eq nil
      cases eq
      have positive := room.1
      simp [folded.fanout, nil, total, weight, empty] at positive

private theorem measured (budget : Budget src c k (c.cost s))
    (run : measure src c k = ok (c.width s))
    (each : ∀ v, Child src k v → Measures (c.width v) (src.writes v)) :
    Populated k ∧ Measures (c.width s) (Values src k) := by
  have returned {a : Search.Language} {call : Result Width}
      (done : call = ok (c.width s)) (h : ∃ w, call = ok w ∧ Measures w a) :
      Measures (c.width s) a := by
    obtain ⟨w, actual, valid⟩ := h
    rw [done] at actual
    cases actual
    exact valid
  cases k with
  | Text n => exact ⟨trivial, returned run (text n)⟩
  | Hex n => exact ⟨trivial, returned run (hex n)⟩
  | Bool => exact ⟨trivial, returned run ⟨_, rfl, boolean⟩⟩
  | Count => exact ⟨trivial, returned run ⟨_, rfl, integer false⟩⟩
  | Int => exact ⟨trivial, returned run ⟨_, rfl, integer true⟩⟩
  | Name keys => exact (names_exact keys.val).accepted run
  | Nullable v => exact ⟨trivial, returned run (nullable (each v rfl))⟩
  | List n v => exact ⟨trivial, returned run (list_exact (each v rfl) n)⟩
  | Record fs => exact ⟨trivial, returned run (record_exact src c.width fs.val
      (fun _ mem => each _ ⟨_, mem, rfl⟩))⟩
  | AnyOf vs =>
    have live := budget.nonempty vs rfl
    exact ⟨live, returned run (alternatives_exact (lang := src.writes) live each)⟩

structure Checked (src : Source S F) (c : Cache S) (s : S) : Prop where
  built : Built src s
  budget : Budget src c (src.kind s) (c.cost s)
  size : Measures (c.width s) (src.writes s)
  keys : Writers.Plain src (src.kind s)
  distinct : Unique src (src.kind s)

theorem checked (made : Made src c s) : Checked src c s := by
  induction made with
  | @node s k o shape spec keys budget stored fold size _ ih =>
    have valid := cost_checked budget (fun v h => (ih v h).budget.valid)
    obtain ⟨live, good⟩ := measured valid size (fun v h => (ih v h).size)
    obtain ⟨plain, unique⟩ := keys_checked keys
    have mask := ok.inj (fold.symm.trans (opening_exact _ _))
    exact ⟨.node shape stored mask spec live (fun v h => (ih v h).built),
      by rw [shape]; exact valid, by rw [spec]; exact good,
      by rw [shape]; exact plain, by rw [shape]; exact unique⟩

/-- info: 'Anna.ShapeConstruction.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked

/-- The global writer lemmas require bounds even on unreachable nodes.
    Give nodes outside the construction domain a leaf kind. Every field
    and child reached from a constructed node retains its original kind. -/
noncomputable def view (src : Source S F) (c : Cache S) : Source S F := by
  classical
  exact {src with kind := fun v => if Made src c v then src.kind v else .Bool}

theorem kind (made : Made src c s) : (view src c).kind s = src.kind s := by
  simp [view, made]

/-- info: 'Anna.ShapeConstruction.kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kind

theorem children (made : Made src c s) (shape : src.kind s = k) :
    ∀ v, Child src k v → Made src c v := by
  cases made with
  | node decl _ _ _ _ _ _ each =>
    rw [← decl, shape] at each
    exact each

/-- info: 'Anna.ShapeConstruction.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms children

private theorem members_view (src : Source S F) (c : Cache S) (fs : List F) (comma : Bool) :
    Members (view src c) fs comma = Members src fs comma := by
  induction fs generalizing comma with
  | nil => rfl
  | cons f fs ih => simp only [Members, ih]; rfl

theorem values (src : Source S F) (c : Cache S) (k : Kind S F) :
    Values (view src c) k = Values src k := by
  cases k with
  | Record fs => simp only [Values, members_view]
  | _ => rfl

/-- info: 'Anna.ShapeConstruction.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms values

theorem built (made : Made src c s) : Built (view src c) s := by
  induction made with
  | @node s k o shape spec keys budget stored fold size all ih =>
    have node := Made.node shape spec keys budget stored fold size all
    have live : Populated k := by
      cases (checked node).built with
      | node decl _ _ _ live =>
        rw [← decl, shape] at live
        exact live
    refine .node ((kind node).trans shape) stored (ok.inj (fold.symm.trans (opening_exact _ _)))
      ?_ live ?_
    · change src.writes s = _
      rw [spec, values]
    · intro v member
      apply ih v
      cases k <;> exact member

/-- info: 'Anna.ShapeConstruction.built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms built

noncomputable def limits (src : Source S F) (c : Cache S) : Writers.Limits (view src c) := by
  refine ⟨fun v => min 127 (c.cost v).depth.val, fun _ => min_le_left _ _, ?_, ?_, ?_⟩
  · intro v
    by_cases made : Made src c v
    · rw [kind made, min_eq_right (checked made).budget.valid.depth]
      exact (checked made).budget.here
    · simp [view, made, Writers.level]
  · intro v child
    by_cases made : Made src c v
    · rw [kind made]
      intro member
      have mem : Child src (src.kind v) child := by
        cases h : src.kind v <;> rw [h] at member <;> exact member
      rw [min_eq_right (checked made).budget.valid.depth,
        min_eq_right (checked (children made rfl child mem)).budget.valid.depth]
      exact ((checked made).budget.below child mem).1
    · simp [view, made, Child]
  · intro v
    by_cases made : Made src c v
    · rw [kind made]
      have plain := (checked made).keys
      cases h : src.kind v <;> rw [h] at plain <;> exact plain
    · simp [view, made, Writers.Plain]

end Anna.ShapeConstruction

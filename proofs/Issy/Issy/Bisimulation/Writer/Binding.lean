import Issy.Bisimulation.Writer.Accounting

/-! Exact first refusal and a closed-form admission criterion for packed queries. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result or.error

def packedModel (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize) (values : Slice Bool) :
    or.frame.Model := ⟨packed sys worlds edges, atoms, values⟩

/-- The base work must fit before the first node is inspected. -/
def binding (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize) (values : Slice Bool)
    (w : Buffer) (world : Std.Usize) (l : Limits) : Outcome or.query.Query :=
  let m := packedModel sys worlds edges atoms values
  proceed (modelBudget m l) fun _ =>
  if world.val ≥ worlds.val then .Err (.World world) else
  proceed (allowance .Nodes w.len l.nodes) fun _ =>
  proceed (represent .Cells (w.length * worlds.val)) fun cells =>
  proceed (allowance .Cells cells l.cells) fun _ =>
  proceed (allowance .Work cells l.work) fun _ =>
  proceed (charges sys atoms l.work cells w.val) fun work =>
  .Ok ⟨m, ⟨w⟩, world, cells, work⟩

variable {sys : Slice Native.Rel} {worlds : Std.Usize}

/-- No model failure or divergence, including on overflow, invalid names and conflicting limits. -/
theorem query_spec (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (values : Slice Bool) (w : Buffer) (world : Std.Usize) (l : Limits) :
    or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world l =
      ok (binding sys worlds edges atoms values w world l) := by
  simp only [or.query.Model.query, model_spec, binding, or.frame.Model.impl.frame,
    or.frame.Frame.impl.worlds, or.frame.Model.impl.atoms, or.formula.Formula.impl.nodes,
    allowance_spec, lift, product_spec, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val]
  cases modelBudget (packedModel sys worlds edges atoms values) l <;> try rfl
  simp only [proceed, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, packedModel,
    show (packed sys worlds edges).worlds = worlds from rfl, charges_spec built]
  split <;> try rfl
  cases allowance .Nodes w.len l.nodes <;> try rfl
  cases represent .Cells (w.length * worlds.val) with
  | Err => rfl
  | Ok cells =>
    simp only [bind_tc_ok]
    cases allowance .Cells cells l.cells <;> try rfl
    cases allowance .Work cells l.work <;> try rfl
    cases charges sys atoms l.work cells w.val <;> rfl

/-- The supplied limits bound three cell counts independently. Model limits are
expanded by `model_ok`. The final work bound subsumes every prefix. -/
def Admitted (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize) (values : Slice Bool)
    (w : Buffer) (world : Std.Usize) (l : Limits) : Prop :=
  modelBudget (packedModel sys worlds edges atoms values) l = .Ok () ∧
  world.val < worlds.val ∧ w.length ≤ l.nodes.val ∧ w.length * worlds.val ≤ l.cells.val ∧
  (∀ node ∈ w.val, Supported sys.length atoms.val node) ∧ requiredWork sys worlds w ≤ l.work.val

/-- Cached costs and borrowed inputs of the returned query. -/
def BoundQuery (sys : Slice Native.Rel) (worlds edges atoms : Std.Usize) (values : Slice Bool)
    (w : Buffer) (world : Std.Usize) (q : or.query.Query) : Prop :=
  q.model = packedModel sys worlds edges atoms values ∧ q.formula = ⟨w⟩ ∧ q.world = world ∧
    q.cells.val = w.length * worlds.val ∧ q.work.val = requiredWork sys worlds w

theorem query_ok (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (values : Slice Bool) (w : Buffer) (world : Std.Usize) (l : Limits) (q : or.query.Query) :
    or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world l = ok (.Ok q) ↔
      Admitted sys worlds edges atoms values w world l ∧
      BoundQuery sys worlds edges atoms values w world q := by
  rw [query_spec built]
  by_cases inside : world.val < worlds.val
  · simp only [Result.ok.injEq, binding, if_neg (Nat.not_le.mpr inside), Admitted,
      BoundQuery, requiredWork, proceed_ok, allowance_ok, represent_ok, Slice.len_val,
      exists_const, core.result.Result.Ok.injEq]
    constructor
    · rintro ⟨u, model, nodes, cells, size, room, base, work, charge, rfl⟩
      obtain ⟨names, sum, fit⟩ := (charges_ok _ _ _ _ _ _ base).mp charge
      rw [size] at sum room
      exact ⟨⟨model, inside, nodes, room, names, sum ▸ fit⟩, rfl, rfl, rfl, size, sum⟩
    · rintro ⟨⟨model, _, nodes, room, names, fit⟩, bound, formula, selected, size, sum⟩
      have base : q.cells.val ≤ l.work.val := by omega
      refine ⟨(), model, nodes, q.cells, size, by omega, base, q.work, ?_, ?_⟩
      · exact (charges_ok _ _ _ _ _ _ base).mpr ⟨names, by rw [sum, size], by omega⟩
      · rw [← bound, ← formula, ← selected]
  · simp [binding, Admitted, inside, Nat.le_of_not_gt inside, proceed_ok]

theorem query_exists (built : Constructed sys worlds) (edges atoms : Std.Usize)
    (values : Slice Bool) (w : Buffer) (world : Std.Usize) (l : Limits) :
    (∃ q, or.query.Model.query (packedModel sys worlds edges atoms values) ⟨w⟩ world l =
      ok (.Ok q)) ↔ Admitted sys worlds edges atoms values w world l := by
  constructor
  · rintro ⟨q, run⟩
    exact ((query_ok built _ _ _ _ _ _ _).mp run).1
  · intro admitted
    have cells := admitted.2.2.2.1
    have work := admitted.2.2.2.2.2
    let q : or.query.Query := ⟨packedModel sys worlds edges atoms values, ⟨w⟩, world,
      Usize.ofNatCore _ (by scalar_tac : w.length * worlds.val < _),
      Usize.ofNatCore _ (by scalar_tac : requiredWork sys worlds w < _)⟩
    exact ⟨q, (query_ok built _ _ _ _ _ _ _).mpr
      ⟨admitted, rfl, rfl, rfl, Usize.ofNatCore_val_eq _, Usize.ofNatCore_val_eq _⟩⟩

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.query_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.query_spec

/-- info: 'Issy.Bisimulation.Writer.query_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.query_ok

/-- info: 'Issy.Bisimulation.Writer.query_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.query_exists

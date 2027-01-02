import Anna.Search
import Anna.Routes

/-! Composition of exact field reads on one record path. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open core.result.Result.Insts
open anna.paths anna.prefix Anna.Paths Anna.Search Anna.Budgets

namespace Anna.Records

def Restrict (w : Language) (budget : Size) : Language :=
  fun xs => w xs ∧ Contains budget xs.length

def Spans (w : Language) (s : Size) : Prop :=
  s.min.val ≤ s.max.val ∧ ∀ n, Contains s n ↔ ∃ xs, w xs ∧ xs.length = n

/-- A residual budget may be wider than the remaining suffix, but it must
    still intersect it. The projection for each individual field is tighter. -/
def Compatible (budget s : Size) : Prop :=
  budget.min.val ≤ budget.max.val ∧ s.min.val ≤ budget.max.val ∧ budget.min.val ≤ s.max.val

private def At (used : Nat) (w : Language) (input : Bytes) : Read → Prop
  | .Ok n => ∃ xs, w xs ∧ xs <+: input ∧ used + xs.length = n.val
  | .Err e => Reads w input (.Err e)

private def Projected (a b : Language) (budget allowed : Size) : Prop :=
  ∀ x, Restrict a allowed x ↔ a x ∧ ∃ y, b y ∧ Contains budget (x.length + y.length)

private theorem projection {a b : Language} {budget allowed field tail : Size}
    (ha : Spans a field) (hb : Spans b tail)
    (exactSize : ∀ n, Contains allowed n ↔ Contains field n ∧
      ∃ k, Contains tail k ∧ Contains budget (n + k)) : Projected a b budget allowed := by
  intro x
  rw [Restrict, exactSize]
  constructor
  · rintro ⟨ax, _, k, tk, good⟩
    obtain ⟨y, by', rfl⟩ := (hb.2 k).mp tk
    exact ⟨ax, y, by', good⟩
  · rintro ⟨ax, y, by', good⟩
    exact ⟨ax, (ha.2 _).mpr ⟨x, ax, rfl⟩, _, (hb.2 _).mpr ⟨y, by', rfl⟩, good⟩

private theorem stopped {a b : Language} {budget allowed : Size} {input : Bytes} {e : Stop}
    (used : Nat) (project : Projected a b budget allowed)
    (read : Reads (Restrict a allowed) input (.Err e)) :
    At used (Restrict (Cat a b) budget) input (.Err e) := by
  have initially (x y : Bytes) (ax : a x) (by' : b y) (len : Contains budget (x ++ y).length) :
      Restrict a allowed x :=
    (project x).mpr ⟨ax, y, by', by simpa using len⟩
  cases e with
  | Cut =>
    obtain ⟨x, valid, pre, lt⟩ := read
    obtain ⟨ax, y, by', good⟩ := (project x).mp valid
    exact ⟨x ++ y, ⟨⟨x, y, rfl, ax, by'⟩, by simpa using good⟩, pre.trans ⟨y, rfl⟩,
      by simp; omega⟩
  | Foreign =>
    constructor
    · rintro ⟨_, ⟨⟨x, y, rfl, ax, by'⟩, len⟩, pre⟩
      have field := initially x y ax by' len
      have left : x <+: x ++ y := ⟨y, rfl⟩
      rcases comparable pre left with h | h
      · exact read.1 ⟨x, field, h⟩
      · exact read.2 ⟨x, field, h⟩
    · rintro ⟨_, ⟨⟨x, y, rfl, ax, by'⟩, len⟩, pre⟩
      exact read.2 ⟨x, initially x y ax by' len, List.IsPrefix.trans ⟨y, rfl⟩ pre⟩

private theorem consumed {a b : Language} {budget remaining : Size}
    {x rest : Bytes} (used : Nat) (free : Free a) (ax : a x)
    (sizes : ∀ n, Contains remaining n ↔ Contains budget (x.length + n))
    (r : Read) (read : At (used + x.length) (Restrict b remaining) rest r) :
    At used (Restrict (Cat a b) budget) (x ++ rest) r := by
  have join (y : Bytes) (valid : Restrict b remaining y) : Restrict (Cat a b) budget (x ++ y) :=
    ⟨⟨x, y, rfl, ax, valid.1⟩, by rw [List.length_append]; exact (sizes _).mp valid.2⟩
  cases r with
  | Ok n =>
    obtain ⟨y, good, pre, len⟩ := read
    exact ⟨_, join y good, append_left _ pre, by rw [List.length_append]; omega⟩
  | Err e =>
    cases e with
    | Cut =>
      obtain ⟨y, good, pre, len⟩ := read
      exact ⟨_, join y good, append_left _ pre, by simp [len]⟩
    | Foreign =>
      constructor
      · rintro ⟨_, ⟨⟨u, y, rfl, au, by'⟩, len⟩, pre⟩
        obtain ⟨rfl, py⟩ := split_left free ax au pre
        rw [List.length_append] at len
        exact read.1 ⟨_, ⟨by', (sizes _).mpr len⟩, py⟩
      · rintro ⟨_, ⟨⟨u, y, rfl, au, by'⟩, len⟩, pre⟩
        obtain ⟨rfl, py⟩ := split_left free au ax pre
        rw [List.length_append] at len
        exact read.2 ⟨_, ⟨by', (sizes _).mpr len⟩, py⟩

/-- The path supplies exact field intervals and the per-field reader
    contract. This witness makes no assertion about a record scan. -/
inductive Row {S : Type} (ops : Scan S) (pass : Pass) :
    List S → Std.U32 → Size → Language → Prop where
  | empty (p : Std.U32) :
      Row ops pass [] p ⟨0#usize, 0#usize⟩ (fun xs => xs = [])
  | cons {f : S} {fs : List S} {p d q radix : Std.U32} {a b : Language}
      {field tail total : Size}
      (count : ops.path_count f = ok radix) (digit : d.val < radix.val)
      (index : p.val = d.val + radix.val * q.val)
      (size : ops.size_on f d = ok (.Ok field)) (interval : Spans a field) (free : Free a)
      (scan : ∀ (budget : Size) (input : Slice Std.U8),
        field.min.val ≤ budget.min.val → budget.min.val ≤ budget.max.val →
        budget.max.val ≤ field.max.val →
        ∃ r, ops.scan f pass d budget input = ok r ∧ Reads (Restrict a budget) input.val r)
      (lower : total.min.val = field.min.val + tail.min.val)
      (upper : total.max.val = field.max.val + tail.max.val)
      (rest : Row ops pass fs q tail b) :
      Row ops pass (f :: fs) p total (Cat a b)

theorem spans {S : Type} {ops : Scan S} {pass : Pass} {fs : List S} {p : Std.U32}
    {total : Size} {a : Language} (row : Row ops pass fs p total a) : Spans a total := by
  induction row with
  | empty =>
    constructor
    · exact le_rfl
    · intro n
      simp [Contains, eq_comm]
  | @cons f fs p d q radix a b field tail total count digit index size ha free scan lo hi rest hb =>
    have oa := ha.1
    have ob := hb.1
    refine ⟨by omega, ?_⟩
    intro n
    constructor
    · intro h
      unfold Contains at h
      let l := max field.min.val (n - tail.max.val)
      have first : Contains field l := by unfold Contains l; omega
      have last : Contains tail (n - l) := by unfold Contains l; omega
      obtain ⟨x, ax, len⟩ := (ha.2 _).mp first
      obtain ⟨y, by', width⟩ := (hb.2 _).mp last
      exact ⟨x ++ y, ⟨x, y, rfl, ax, by'⟩, by rw [List.length_append]; unfold l at *; omega⟩
    · rintro ⟨_, ⟨x, y, rfl, ax, by'⟩, rfl⟩
      have hx := (ha.2 _).mpr ⟨x, ax, rfl⟩
      have hy := (hb.2 _).mpr ⟨y, by', rfl⟩
      unfold Contains at *
      rw [List.length_append]
      omega

/-- info: 'Anna.Records.spans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spans

private theorem digit_exact (p d q radix : Std.U32) (small : d.val < radix.val)
    (idx : p.val = d.val + radix.val * q.val) :
    anna.paths.split p radix = ok (d, q) := by
  have room : p.val < radix.val * (q.val + 1) := by rw [Nat.mul_succ]; omega
  obtain ⟨x, y, run, _, _, _, unique⟩ := Routes.split_exact p radix _ (by omega) room
  obtain ⟨u, v⟩ := unique _ _ small idx
  rw [(UScalar.eq_equiv _ _).mpr u, (UScalar.eq_equiv _ _).mpr v]
  exact run

private theorem atZero (a : Language) (input : Bytes) (r : Read) :
    At 0 a input r → Reads a input r := by
  cases r with
  | Err _ => exact id
  | Ok n =>
    rintro ⟨xs, h, p, len⟩
    exact ⟨xs, h, p, by omega⟩

private def Valid {S : Type} (ops : Scan S) (pass : Pass) (fields : Slice S)
    (input : Slice Std.U8) (goal : Language)
    (s : Std.U32 × Size × Size × Std.Usize × Std.Usize) : Prop :=
  let (path, total, budget, used, i) := s
  i.val ≤ fields.val.length ∧ used.val ≤ input.val.length ∧ Compatible budget total ∧
    ∃ w, Row ops pass (fields.val.drop i.val) path total w ∧
      ∀ r, At used.val (Restrict w budget) (input.val.drop used.val) r → Reads goal input.val r

/-- The record loop consumes exactly an admitted record prefix of the
    input, stops on a strict cut, or rejects when no completion exists.
    The measure counts fields rather than bytes, so empty fields progress. -/
theorem sequence_exact {S : Type} (ops : Scan S) (fields : Slice S) (pass : Pass)
    (p : Std.U32) (total budget : Size) (input : Slice Std.U8) (a : Language)
    (row : Row ops pass fields.val p total a) (compatible : Compatible budget total) :
    ∃ r, anna.paths.sequence ops fields pass p total budget input = ok r ∧
      Reads (Restrict a budget) input.val r := by
  suffices run : anna.paths.sequence ops fields pass p total budget input
      ⦃ r => Reads (Restrict a budget) input.val r ⦄ from spec_imp_exists run
  unfold anna.paths.sequence sequence_loop
  apply loop.spec_decr_nat (inv := Valid ops pass fields input (Restrict a budget))
    (measure := fun s => fields.val.length - s.2.2.2.2.val)
  · rintro ⟨path, size, room, used, i⟩
      ⟨ile, ule, ok, w, plan, assemble⟩
    simp only [sequence_loop.body]
    by_cases more : i < fields.len
    · have lt : i.val < fields.val.length := by simpa using more
      obtain ⟨f, item, fv⟩ := spec_imp_exists (fields.index_usize_spec i lt)
      rw [List.drop_eq_getElem_cons lt, ← fv] at plan
      cases plan with
      | @cons _ _ _ digit rest radix u v field tail _ count small pathEq onPath span free scan lo hi row' =>
        have split := digit_exact path digit rest radix small pathEq
        have suffix := spans row'
        obtain ⟨bl, bh, bt⟩ := ok
        obtain ⟨low, lowRun, lowVal, _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := size.min) (y := field.min) (by omega))
        obtain ⟨high, highRun, highVal, _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := size.max) (y := field.max) (by omega))
        have l : low = tail.min := by rw [UScalar.eq_equiv]; omega
        have h : high = tail.max := by rw [UScalar.eq_equiv]; omega
        subst low high
        obtain ⟨allowed, project, ordered, exactSize⟩ :=
          field_exact room field tail span.1 suffix.1 bl (by omega) (by omega)
        have proj := projection span suffix exactSize
        have lowField := ((exactSize allowed.min.val).mp ⟨le_rfl, ordered⟩).1.1
        have highField := ((exactSize allowed.max.val).mp ⟨ordered, le_rfl⟩).1.2
        obtain ⟨sub, subRun, subEq⟩ := remaining input used ule
        obtain ⟨r, read, correct⟩ := scan allowed sub lowField ordered highField
        rw [subEq] at correct
        simp only [more, ite_true, item, count, split, bind_tc_ok]
        conv => lhs; whnf
        simp only [onPath, CoreOpsTry.branch, lowRun, highRun, project,
          subRun, read, bind_tc_ok]
        cases r with
        | Err e =>
          simp only [CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          exact assemble _ (stopped used.val proj correct)
        | Ok n =>
          obtain ⟨x, valid, pre, len⟩ := correct
          obtain ⟨ax, y, by', sizes⟩ := (proj x).mp valid
          have last := (suffix.2 _).mpr ⟨y, by', rfl⟩
          have consumedLe : used.val + n.val ≤ input.val.length := by
            have le := pre.length_le
            rw [List.length_drop] at le
            omega
          obtain ⟨next, hu, uv⟩ := spec_imp_exists
            (UScalar.add_spec (x := used) (y := n) (by
              rw [UScalar.max_USize_eq]; exact consumedLe.trans input.length_ineq))
          obtain ⟨rem, remRun, remOrd, remExact⟩ :=
            after_exact room n (by unfold Contains at sizes; omega) bl
          have within := (remExact y.length).mpr (by rwa [← len])
          have nextFit : Compatible rem tail := by
            unfold Contains at within last
            exact ⟨remOrd, by omega, by omega⟩
          obtain ⟨j, hj, jv⟩ := spec_imp_exists
            (UScalar.add_spec (x := i) (y := 1#usize) (by
              rw [UScalar.max_USize_eq]; exact lt.trans_le fields.length_ineq))
          have succ : j.val = i.val + 1 := by simpa using jv
          simp only [hu, remRun, hj, bind_tc_ok, spec_ok]
          refine ⟨⟨by omega, by omega, nextFit, v, ?_, ?_⟩, by omega⟩
          · rw [succ]
            exact row'
          · intro r h
            apply assemble
            obtain ⟨bytes, eq⟩ := pre
            rw [← eq]
            rw [uv, ← len, ← List.drop_drop, ← eq, List.drop_left] at h
            rw [← len] at remExact
            exact consumed used.val free ax remExact r h
    · have last : i.val = fields.val.length := by
        have : fields.val.length ≤ i.val := by simpa using more
        omega
      rw [last, List.drop_length] at plan
      cases plan with
      | empty =>
        have zero : room.min.val = 0 := Nat.eq_zero_of_le_zero ok.2.2
        simp only [more, ite_false, spec_ok]
        exact assemble _ ⟨[], ⟨rfl, by simp [Contains, zero]⟩, List.nil_prefix, by simp⟩
  · refine ⟨by simp, by simp, compatible, a, by simpa using row, ?_⟩
    simpa using atZero (Restrict a budget) input.val

/-- info: 'Anna.Records.sequence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sequence_exact

/-- The size loop follows the same mixed-radix digits as the record
    reader. Every intermediate sum fits the final path maximum. -/
theorem record_size {S : Type} {ops : Scan S} {fields : Slice S} {pass : Pass}
    {p : Std.U32} {total : Size} {a : Language}
    (row : Row ops pass fields.val p total a) (fits : total.max.val ≤ Routes.sliceMax.val) :
    anna.paths.record_size ops fields p = ok (.Ok total) ∧ Spans a total := by
  refine ⟨?_, spans row⟩
  let inv := fun s : Std.U32 × Size × Std.Usize =>
    let (path, sum, i) := s
    i.val ≤ fields.val.length ∧ Routes.Bounded sum ∧
      ∃ w tail, Row ops pass (fields.val.drop i.val) path tail w ∧
        total.min.val = sum.min.val + tail.min.val ∧ total.max.val = sum.max.val + tail.max.val
  suffices run : anna.paths.record_size ops fields p ⦃ r => r = .Ok total ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists run
    exact eq
  have init : Size.fixed 0#usize = ok ⟨0#usize, 0#usize⟩ := by
    simp [Size.fixed, massert, UScalar.le_equiv, lift]
  simp only [anna.paths.record_size, init, bind_tc_ok, record_size_loop]
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => fields.val.length - s.2.2.val)
  · rintro ⟨path, sum, i⟩ ⟨le, bounded, w, remaining, plan, low, high⟩
    simp only [record_size_loop.body]
    by_cases more : i < fields.len
    · have lt : i.val < fields.val.length := by simpa using more
      obtain ⟨f, item, fv⟩ := spec_imp_exists (fields.index_usize_spec i lt)
      rw [List.drop_eq_getElem_cons lt, ← fv] at plan
      cases plan with
      | @cons _ _ _ digit rest radix u v field tail _ count small pathEq onPath span free scan lo hi row' =>
        have split := digit_exact path digit rest radix small pathEq
        obtain ⟨next, add, bound, minEq, maxEq, _⟩ := Routes.plus_exact sum field bounded
          ⟨span.1, by omega⟩ (by omega)
        obtain ⟨j, inc, val⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            rw [UScalar.max_USize_eq]; exact lt.trans_le fields.length_ineq))
        have succ : j.val = i.val + 1 := by simpa using val
        simp only [more, ite_true, item, count, split, bind_tc_ok]
        conv => lhs; whnf
        simp only [onPath, CoreOpsTry.branch, add, inc, bind_tc_ok, spec_ok]
        exact ⟨⟨by omega, bound, v, tail, by rw [succ]; exact row', by omega, by omega⟩, by omega⟩
    · have last : i.val = fields.val.length := by
        have : fields.val.length ≤ i.val := by simpa using more
        omega
      rw [last, List.drop_length] at plan
      cases plan
      simp only [more, ite_false, spec_ok]
      have minEq : sum.min = total.min := by rw [UScalar.eq_equiv]; simpa using low.symm
      have maxEq : sum.max = total.max := by rw [UScalar.eq_equiv]; simpa using high.symm
      rw [show sum = total from by cases sum; cases total; congr]
  · refine ⟨by simp, ⟨le_rfl, Nat.zero_le _⟩, a, total, by simpa using row, by simp, by simp⟩

/-- info: 'Anna.Records.record_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_size

end Anna.Records

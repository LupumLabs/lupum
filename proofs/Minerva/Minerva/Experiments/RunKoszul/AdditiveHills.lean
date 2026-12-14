import Minerva.Experiments.RunKoszul.AdditiveSchedule
import Mathlib.Data.List.Sort

/-! Stable serialization of additive schedules. A route counts literal adjacent
exchanges, and its replay always starts from the supplied complete history. -/

namespace Minerva.Experiments.RunKoszul.AdditiveHills

open EndingCells AdditiveSchedule

/-- A word transformation made of the indicated adjacent interchanges. -/
inductive Crossings {E : Type} (can : E → E → Prop) : Nat → List E → List E → Prop where
  | refl (w : List E) : Crossings can 0 w w
  | one (head : List E) (a b : E) (tail : List E) (allow : can a b) :
      Crossings can 1 (head ++ a :: b :: tail) (head ++ b :: a :: tail)
  | trans {n m : Nat} {u v w : List E} (p : Crossings can n u v) (q : Crossings can m v w) :
      Crossings can (n+m) u w

private theorem prepend {E : Type} {can : E → E → Prop} {n : Nat} {u v : List E}
    (p : Crossings can n u v) (front : List E) : Crossings can n (front ++ u) (front ++ v) := by
  induction p with
  | refl => exact .refl _
  | one head a b tail ok => simpa only [List.append_assoc] using Crossings.one (front ++ head) a b tail ok
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- An inversion credit for each reversed pair of keys in the original word. -/
def inversions {E : Type} (key : E → Nat) : List E → Nat
  | [] => 0
  | a :: tail => (tail.filter (fun b => key b < key a)).length + inversions key tail

private theorem insert_route {E : Type} {can : E → E → Prop} (key : E → Nat) (a : E) (tail : List E)
    (movable : ∀ b ∈ tail, key b < key a → can a b) :
    ∃ n, n ≤ (tail.filter (fun b => key b < key a)).length ∧
      Crossings can n (a :: tail) (List.orderedInsert (fun x y => key x ≤ key y) a tail) := by
  induction tail with
  | nil => exact ⟨0, by simp, .refl _⟩
  | cons b tail ih =>
    by_cases stop : key a ≤ key b
    · simp only [List.orderedInsert_cons, if_pos stop]
      exact ⟨0, Nat.zero_le _, .refl _⟩
    · have less : key b < key a := by omega
      obtain ⟨n, bound, route⟩ := ih (fun x hx => movable x (.tail _ hx))
      have head := Crossings.one [] a b tail (movable b (.head _) less)
      refine ⟨1+n, ?_, ?_⟩
      · simp only [List.filter_cons, decide_eq_true less, if_true, List.length_cons]; omega
      · simp only [List.orderedInsert_cons, if_neg stop]
        exact .trans head (prepend route [b])

/-- A stable key sort emits at most one literal exchange per initial inversion. -/
theorem sort_route {E : Type} {can : E → E → Prop} (key : E → Nat) (w : List E)
    (policy : w.Pairwise (fun a b => key b < key a → can a b)) :
    ∃ n, n ≤ inversions key w ∧
      Crossings can n w (w.insertionSort (fun a b => key a ≤ key b)) := by
  induction w with
  | nil => exact ⟨_, le_rfl, .refl _⟩
  | cons a tail ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp policy
    obtain ⟨n, bound, earlier⟩ := ih later
    let cmp := fun x y => key x ≤ key y
    obtain ⟨m, size, place⟩ := insert_route key a (tail.insertionSort cmp)
      (fun b hb => first b ((List.mem_insertionSort cmp).mp hb))
    have same := ((List.perm_insertionSort cmp tail).filter (fun b => decide (key b < key a))).length_eq
    refine ⟨n+m, ?_, .trans (prepend earlier [a]) place⟩
    simp only [inversions]; omega

/-- The shared axis word determines a name from the next count on its own axis. -/
def Aligned (p : Progress) : List Marker → Prop
  | [] => True
  | e :: tail => e.ordinal = p.count e.axis + 1 ∧ Aligned (p.advance e.axis) tail

private theorem aligned_append (p : Progress) (head tail : List Marker) :
    Aligned p (head ++ tail) ↔ Aligned p head ∧ Aligned (p.follow (head.map Marker.axis)) tail := by
  induction head generalizing p with
  | nil => simp [Aligned]
  | cons a head ih => simp only [List.cons_append, List.map_cons, Progress.follow_cons, Aligned, ih, and_assoc]

/-- The signed unit change is intrinsic to the named action. -/
def effect (M : Model) (e : Marker) : Int :=
  ((M.profile e.axis).height e.ordinal : Int) - ((M.profile e.axis).height (e.ordinal-1) : Int)

/-- Moving the right event left does not raise the charge at the changed prefix. -/
def Dominates (M : Model) (a b : Marker) : Prop := a.axis ≠ b.axis ∧ effect M b ≤ effect M a

/-- Counted paths in the existing graph of genuine complete schedules. -/
inductive Actual (M : Model) : Nat → M.Complete → M.Complete → Prop where
  | refl (w : M.Complete) : Actual M 0 w w
  | one {u v : M.Complete} (edge : Flip M.automaton Progress.zero u.1 v.1) : Actual M 1 u v
  | trans {n m : Nat} {u v w : M.Complete} (left : Actual M n u v) (right : Actual M m v w) :
      Actual M (n+m) u w

theorem Actual.flips {M : Model} {n : Nat} {u v : M.Complete} (p : Actual M n u v) :
    Flips M.automaton Progress.zero u.1 v.1 := by
  induction p with
  | refl => exact .refl
  | one e => exact .single e
  | trans _ _ a b => exact a.trans b

private theorem load_step (M : Model) (p : Progress) (e : Marker) (aligned : e.ordinal = p.count e.axis+1) :
    (M.load (p.advance e.axis) : Int) = M.load p + effect M e := by
  cases e with
  | mk axis i => cases axis <;> simp_all [Progress.count, Progress.advance, Model.load, Model.profile, effect] <;> omega

private theorem down_inside (M : Model) (p : Progress) (leftAxis : Axis) (top : M.inside (p.advance leftAxis)) : M.inside p := by
  cases leftAxis <;> simp [Model.inside, Progress.advance] at * <;> omega

private theorem replay_square {M : Model} {u : M.Complete} (front : List Axis) (leftAxis rightAxis : Axis) (tail : List Axis)
    (word : u.1.word = front ++ leftAxis :: rightAxis :: tail)
    (safeCorner : ∀ p, M.automaton.execute Progress.zero front = some p → M.safe p →
      M.safe (p.advance leftAxis) → M.safe ((p.advance leftAxis).advance rightAxis) → M.automaton.declared p leftAxis rightAxis) :
    ∃ v : M.Complete, v.1.word = front ++ rightAxis :: leftAxis :: tail ∧ Actual M 1 u v := by
  have run := M.complete_execute u
  change M.automaton.execute Progress.zero u.1.word = some M.target at run
  rw [word, execute_append] at run
  obtain ⟨p, before, following⟩ := Option.bind_eq_some_iff.mp run
  change (M.step p leftAxis >>= fun q => M.step q rightAxis >>= fun top => M.automaton.execute top tail) = _ at following
  obtain ⟨q, ea, left⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨top, eb, suffix⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨sp, sa, rfl⟩ := M.step_eq_some_iff.mp ea
  obtain ⟨_, stop, rfl⟩ := M.step_eq_some_iff.mp eb
  have square := safeCorner p before sp sa stop
  obtain ⟨_, _, _, sb, _⟩ := M.declared_iff.mp square
  have eb' := M.step_eq_some_iff.mpr ⟨sp, sb, rfl⟩
  have ea' := M.step_eq_some_iff.mpr ⟨sb, p.advance_comm leftAxis rightAxis ▸ stop, (p.advance_comm leftAxis rightAxis)⟩
  have changed : M.execute (front ++ rightAxis :: leftAxis :: tail) = some M.target := by
    rw [Model.execute, execute_append, before]
    change (M.step p rightAxis >>= fun q => M.step q leftAxis >>= fun z => M.automaton.execute z tail) = _
    rw [eb']; change (M.step (p.advance rightAxis) leftAxis >>= fun z => M.automaton.execute z tail) = _
    rw [ea']; exact suffix
  let v := M.completeOf _ changed
  exact ⟨v, rfl, .one (.swap ⟨front, p, before⟩ leftAxis rightAxis tail square word rfl)⟩

private theorem dominance_one (M : Model) (head : List Marker) (a b : Marker) (tail : List Marker)
    (rule : Dominates M a b) (u : M.Complete) (word : u.1.word = (head ++ a :: b :: tail).map Marker.axis)
    (aligned : Aligned .zero (head ++ a :: b :: tail)) :
    Aligned .zero (head ++ b :: a :: tail) ∧
      ∃ v : M.Complete, v.1.word = (head ++ b :: a :: tail).map Marker.axis ∧ Actual M 1 u v := by
  obtain ⟨headOK, aName, bName, tailOK⟩ := (aligned_append _ _ _).mp aligned
  let p := Progress.zero.follow (head.map Marker.axis)
  have bFresh : b.ordinal = p.count b.axis+1 := by simpa only [Progress.count_advance_of_ne _ rule.1] using bName
  constructor
  · apply (aligned_append _ _ _).mpr
    exact ⟨headOK, bFresh, by simpa only [Progress.count_advance_of_ne _ rule.1.symm] using aName,
      p.advance_comm a.axis b.axis ▸ tailOK⟩
  · simp only [List.map_append, List.map_cons] at word ⊢
    apply replay_square _ _ _ _ word
    intro q before sp sa top
    obtain rfl := M.execute_eq_some_follow before
    have inside := down_inside M (p.advance b.axis) a.axis (p.advance_comm a.axis b.axis ▸ top.1)
    have old := load_step M p a aName
    have new := load_step M p b bFresh
    have comp := rule.2
    have paid : M.load (p.advance a.axis) ≤ M.cap := sa.2
    exact M.declared_iff.mpr ⟨rule.1, sp, sa, ⟨inside, by change M.load (p.advance b.axis) ≤ M.cap; omega⟩, top⟩

/-- Any certified list of non-increasing exchanges can be replayed from its own
complete history; every intermediate word has the correct named occurrences. -/
theorem replay_dominance {M : Model} {n : Nat} {w v : List Marker} (p : Crossings (Dominates M) n w v)
    (u : M.Complete) (word : u.1.word = w.map Marker.axis) (aligned : Aligned .zero w) :
    Aligned .zero v ∧ ∃ o : M.Complete, o.1.word = v.map Marker.axis ∧ Actual M n u o := by
  induction p generalizing u with
  | refl => exact ⟨aligned, u, word, .refl _⟩
  | one head a b tail allow => exact dominance_one M head a b tail allow u word aligned
  | trans _ _ first second =>
    obtain ⟨midOK, mid, middle, r⟩ := first u word aligned
    obtain ⟨endOK, out, finish, s⟩ := second mid middle midOK
    exact ⟨endOK, out, finish, .trans r s⟩

/-- Recover every immutable event name from the actual chain counters. -/
def names (p : Progress) : List Axis → List Marker
  | [] => []
  | axis :: rest => ⟨axis, p.count axis+1⟩ :: names (p.advance axis) rest

private theorem names_axis (p : Progress) (w : List Axis) : (names p w).map Marker.axis = w := by
  induction w generalizing p <;> simp [names, *]

private theorem names_aligned (p : Progress) (w : List Axis) : Aligned p (names p w) := by
  induction w generalizing p <;> simp [names, Aligned, *]

private theorem mem_names (p : Progress) (w : List Axis) (e : Marker) :
    e ∈ names p w ↔ p.count e.axis < e.ordinal ∧ e.ordinal ≤ (p.follow w).count e.axis := by
  induction w generalizing p with
  | nil => simp [names]
  | cons axis w ih =>
    cases e with
    | mk other i =>
      by_cases same : axis = other
      · subst axis
        simp only [names, List.mem_cons, Marker.mk.injEq, true_and, ih, Progress.count_advance_same, Progress.follow_cons]
        rw [Progress.follow_count, Progress.count_advance_same]
        omega
      · simp only [names, List.mem_cons, Marker.mk.injEq, ih, Progress.follow_cons, Progress.count_advance_of_ne _ same]
        simp [Ne.symm same]

private theorem names_ordered (p : Progress) (w : List Axis) :
    (names p w).Pairwise (fun x y => x.axis = y.axis → x.ordinal < y.ordinal) := by
  induction w generalizing p with
  | nil => simp [names]
  | cons axis tail ih =>
    apply List.pairwise_cons.mpr ⟨?_, ih _⟩
    intro e he same
    have above := ((mem_names _ _ _).mp he).1
    change axis = e.axis at same
    change p.count axis+1 < e.ordinal
    simpa only [← same, Progress.count_advance_same] using above

private theorem earlier_axis {w : List Marker} {a b : Marker}
    (chain : w.Pairwise (fun x y => x.axis = y.axis → x.ordinal < y.ordinal))
    (ha : a ∈ w) (hb : b ∈ w) (same : a.axis = b.axis) (le : a.ordinal ≤ b.ordinal) :
    w.idxOf a ≤ w.idxOf b := by
  by_contra! backwards
  have ia := List.idxOf_lt_length_of_mem ha
  have ib := List.idxOf_lt_length_of_mem hb
  have before := List.pairwise_iff_getElem.mp chain _ _ ib ia backwards
  rw [List.getElem_idxOf ib, List.getElem_idxOf ia] at before
  have bad := before same.symm
  omega

/-- A packet is a consecutive portion of one chain with an ascent ending at its
named peak and a following descent. A nondecreasing idempotent peak assignment
partitions the chain into intervals and puts the indicated peak in each interval.
Residual heights at consecutive packet boundaries may be positive. -/
structure Packets (M : Model) where
  peak : Axis → Nat → Nat
  valid : ∀ axis i, 0 < i → i ≤ (M.profile axis).length →
    0 < peak axis i ∧ peak axis i ≤ (M.profile axis).length
  ordered : ∀ axis i j, 0 < i → i ≤ j → j ≤ (M.profile axis).length → peak axis i ≤ peak axis j
  fixed : ∀ axis i, 0 < i → i ≤ (M.profile axis).length → peak axis (peak axis i) = peak axis i
  phase : ∀ e : Marker, e.Valid M → effect M e = if e.ordinal ≤ peak e.axis e.ordinal then 1 else -1

def Packets.apex {M : Model} (pack : Packets M) (e : Marker) : Marker := ⟨e.axis, pack.peak e.axis e.ordinal⟩

def peakTime {M : Model} (pack : Packets M) (w : List Marker) (e : Marker) : Nat := w.idxOf (pack.apex e)

/-- Stable serialization, with the original schedule determining the peak order. -/
def serial {M : Model} (pack : Packets M) (u : M.Complete) : List Marker :=
  let w := names .zero u.1.word
  w.insertionSort (fun x y => peakTime pack w x ≤ peakTime pack w y)

private theorem complete_names (M : Model) (u : M.Complete) (e : Marker) :
    e ∈ names .zero u.1.word ↔ e.Valid M := by
  rw [mem_names, Progress.count_zero, Progress.follow_count, Progress.count_zero, Nat.zero_add, M.complete_count]
  rfl

private theorem peak_policy {M : Model} (pack : Packets M) (u : M.Complete) :
    let w := names .zero u.1.word
    w.Pairwise (fun x y => peakTime pack w y < peakTime pack w x → Dominates M x y) := by
  intro w
  have chain := names_ordered .zero u.1.word
  have nodup : w.Nodup := List.nodup_iff_pairwise_ne.mpr (chain.imp (fun h same => by subst_vars; exact (Nat.lt_irrefl _ (h rfl))))
  have clock : w.Pairwise (fun x y => w.idxOf x < w.idxOf y) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rwa [nodup.idxOf_getElem i hi, nodup.idxOf_getElem j hj]
  apply (clock.and chain).imp_of_mem
  intro x y hx hy orders backwards
  have vx := (complete_names M u x).mp hx
  have vy := (complete_names M u y).mp hy
  have px : pack.apex x ∈ w := (complete_names M u _).mpr (pack.valid _ _ vx.1 vx.2)
  have py : pack.apex y ∈ w := (complete_names M u _).mpr (pack.valid _ _ vy.1 vy.2)
  refine ⟨?_, ?_⟩
  · intro same
    have xy := orders.2 same
    have ord := pack.ordered x.axis x.ordinal y.ordinal vx.1 xy.le (same ▸ vy.2)
    have h := earlier_axis chain px py same (by simpa only [Packets.apex, ← same] using ord)
    exact (Nat.not_lt_of_ge h) backwards
  · rw [pack.phase x vx, pack.phase y vy]
    split <;> split <;> rename_i hyPhase hxPhase <;> try decide
    have one := earlier_axis chain px hx rfl (by dsimp [Packets.apex]; omega)
    have two := earlier_axis chain hy py rfl (by dsimp [Packets.apex]; omega)
    change w.idxOf (pack.apex y) < w.idxOf (pack.apex x) at backwards
    change w.idxOf (pack.apex x) ≤ w.idxOf x at one
    change w.idxOf y ≤ w.idxOf (pack.apex y) at two
    have before := orders.1
    omega

/-- The canonical serialization preserves the concrete cap, all named per-axis
orders, and the original peak order. Its word-level proof counts literal flips. -/
theorem normalize {M : Model} (pack : Packets M) (u : M.Complete) :
    let w := names .zero u.1.word
    ∃ n, n ≤ inversions (peakTime pack w) w ∧ ∃ o : M.Complete,
      o.1.word = (serial pack u).map Marker.axis ∧ Actual M n u o := by
  intro w
  obtain ⟨n, bound, route⟩ := sort_route (peakTime pack w) w (peak_policy pack u)
  obtain ⟨_, o, word, actual⟩ := replay_dominance route u (names_axis _ _).symm (names_aligned _ _)
  exact ⟨n, bound, o, word, actual⟩

/-- Equal peak keys form consecutive blocks in the normalized word. -/
theorem serial_ordered {M : Model} (pack : Packets M) (u : M.Complete) :
    let key := peakTime pack (names .zero u.1.word)
    (serial pack u).Pairwise (fun x y => key x ≤ key y) := by
  intro key
  letI : Std.Total (fun x y => key x ≤ key y) := ⟨fun x y => le_total _ _⟩
  letI : IsTrans Marker (fun x y => key x ≤ key y) := ⟨fun _ _ _ => Nat.le_trans⟩
  exact List.pairwise_insertionSort _ _

/-- Each pair of event positions can pay at most one inversion. -/
theorem inversions_bound {E : Type} (key : E → Nat) (w : List E) :
    2 * inversions key w ≤ w.length * (w.length-1) := by
  induction w with
  | nil => simp [inversions]
  | cons a tail ih =>
    have filterBound := List.length_filter_le (fun b => decide (key b < key a)) tail
    cases size : tail.length with
    | zero => simp only [size, Nat.zero_mul, Nat.zero_sub] at ih filterBound; simp [inversions, size]; omega
    | succ k =>
      simp only [List.length_cons, inversions, size, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ] at *
      omega

/-- Counter after the right block's first `j` events and the left block's
first `i`. The two independent progress increments commute. -/
def corner (p : Progress) (leftAxis rightAxis : Axis) (i j : Nat) : Progress :=
  (p.follow (List.replicate j rightAxis)).follow (List.replicate i leftAxis)

private theorem replicate_last (p : Progress) (axis : Axis) (n : Nat) :
    p.follow (List.replicate (n+1) axis) = (p.follow (List.replicate n axis)).advance axis := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, Progress.follow_cons] using ih (p.advance axis)

private theorem commute_replicate (p : Progress) (moving fixedAxis : Axis) (n : Nat) :
    (p.advance moving).follow (List.replicate n fixedAxis) = (p.follow (List.replicate n fixedAxis)).advance moving := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, Progress.follow_cons]
    rw [p.advance_comm moving fixedAxis, ih]

private theorem corner_zero_right (p : Progress) (x y : Axis) (i : Nat) :
    corner p x y i 0 = p.follow (List.replicate i x) := by simp [corner]

private theorem corner_left (p : Progress) (x y : Axis) (i j : Nat) :
    corner p x y (i+1) j = (corner p x y i j).advance x := replicate_last _ _ _

private theorem corner_right (p : Progress) (x y : Axis) (i j : Nat) :
    corner p x y i (j+1) = (corner p x y i j).advance y := by
  rw [corner, replicate_last p y j, commute_replicate]; rfl

private theorem take_one_across (M : Model) (x y : Axis) (n : Nat) (front tail : List Axis)
    (u : M.Complete) (word : u.1.word = front ++ List.replicate n x ++ y :: tail)
    (cells : ∀ i < n, M.automaton.declared ((Progress.zero.follow front).follow (List.replicate i x)) x y) :
    ∃ v : M.Complete, v.1.word = front ++ y :: (List.replicate n x ++ tail) ∧ Actual M n u v := by
  induction n generalizing front u with
  | zero => exact ⟨u, by simpa using word, .refl _⟩
  | succ n ih =>
    have run : u.1.word = (front ++ [x]) ++ List.replicate n x ++ y :: tail := by
      simpa only [List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append] using word
    have remaining (i : Nat) (hi : i < n) := cells (i+1) (by omega)
    obtain ⟨mid, middle, previous⟩ := ih (front ++ [x]) u run (fun i hi => by
      simpa only [Progress.follow_append, Progress.follow_cons, Progress.follow_nil, List.replicate_succ] using remaining i hi)
    have middle' : mid.1.word = front ++ x :: y :: (List.replicate n x ++ tail) := by simpa using middle
    obtain ⟨last, lastWord, flip⟩ := replay_square front x y _ middle' (fun q before _ _ _ => by
      rw [M.execute_eq_some_follow before]; exact cells 0 (Nat.zero_lt_succ _))
    exact ⟨last, by simpa only [List.replicate_succ, List.cons_append] using lastWord, .trans previous flip⟩

/-- A safe two-axis rectangle in an actual complete history expands to exactly
the product of the two block lengths many declared whole-square flips. The
unaffected initial prefix and final suffix are kept on each emitted flip. -/
theorem expand_rectangle (M : Model) (x y : Axis) (different : x ≠ y) (m n : Nat)
    (front tail : List Axis) (u : M.Complete)
    (word : u.1.word = front ++ List.replicate m x ++ List.replicate n y ++ tail)
    (safe : ∀ i ≤ m, ∀ j ≤ n, M.safe (corner (Progress.zero.follow front) x y i j)) :
    ∃ v : M.Complete, v.1.word = front ++ List.replicate n y ++ List.replicate m x ++ tail ∧ Actual M (m*n) u v := by
  induction n generalizing front u with
  | zero => exact ⟨u, by simpa using word, by simpa using Actual.refl u⟩
  | succ n ih =>
    have start : u.1.word = front ++ List.replicate m x ++ y :: (List.replicate n y ++ tail) := by
      simpa only [List.replicate_succ, List.append_assoc, List.cons_append] using word
    obtain ⟨mid, middle, moves⟩ := take_one_across M x y m front _ u start (fun i hi => by
      apply M.declared_iff.mpr
      refine ⟨different, safe i hi.le 0 (by omega), ?_, ?_, ?_⟩
      · simpa only [corner_left, corner_zero_right] using safe (i+1) (by omega) 0 (by omega)
      · simpa only [corner_right, corner_zero_right] using safe i hi.le 1 (by omega)
      · simpa only [corner_right, corner_left, corner_zero_right] using safe (i+1) (by omega) 1 (by omega))
    have middle' : mid.1.word = (front ++ [y]) ++ List.replicate m x ++ List.replicate n y ++ tail := by
      simpa [List.append_assoc] using middle
    obtain ⟨last, lastWord, remaining⟩ := ih (front ++ [y]) mid middle' (fun i hi j hj => by
      simpa only [corner, Progress.follow_append, Progress.follow_cons, Progress.follow_nil, List.replicate_succ]
        using safe i hi (j+1) (by omega))
    refine ⟨last, by simpa [List.replicate_succ, List.append_assoc] using lastWord, ?_⟩
    simpa only [Nat.mul_succ, Nat.add_comm] using moves.trans remaining

/-- The untouched axis of a cross-chain block interchange. -/
def third : Axis → Axis → Axis
  | .a, .b | .b, .a => .c
  | .a, .c | .c, .a => .b
  | _, _ => .a

private theorem third_ne (x y : Axis) (diff : x ≠ y) : third x y ≠ x ∧ third x y ≠ y := by
  cases x <;> cases y <;> simp_all [third]

private theorem load_axes (M : Model) (p : Progress) (x y : Axis) (diff : x ≠ y) :
    M.load p = (M.profile x).height (p.count x) + (M.profile y).height (p.count y) +
      (M.profile (third x y)).height (p.count (third x y)) := by
  cases x <;> cases y <;> simp_all [third, Model.load, Model.profile, Progress.count] <;> omega

private theorem corner_count (p : Progress) (x y axis : Axis) (i j : Nat) :
    (corner p x y i j).count axis = p.count axis + (if axis=y then j else 0) + (if axis=x then i else 0) := by
  simp [corner, Progress.follow_count, List.count_replicate]
  have symmetric (u v : Axis) (n : Nat) : (if u=v then n else 0) = (if v=u then n else 0) := by
    by_cases h : u=v
    · simp [h]
    · simp [h, Ne.symm h]
  rw [symmetric y axis j, symmetric x axis i]

private theorem corner_load (M : Model) (p : Progress) (x y : Axis) (diff : x ≠ y) (i j : Nat) :
    M.load (corner p x y i j) = (M.profile x).height (p.count x + i) + (M.profile y).height (p.count y + j) +
      (M.profile (third x y)).height (p.count (third x y)) := by
  rw [load_axes M _ x y diff]
  simp [corner_count, diff, Ne.symm diff, (third_ne x y diff).1, (third_ne x y diff).2]

private theorem inside_counts (M : Model) (p : Progress) :
    M.inside p ↔ ∀ axis, p.count axis ≤ (M.profile axis).length := by
  constructor
  · intro h axis
    cases axis with
    | a => exact h.1
    | b => exact h.2.1
    | c => exact h.2.2
  · intro h; exact ⟨h .a, h .b, h .c⟩

private theorem rectangle_safe (M : Model) (p : Progress) (x y : Axis) (diff : x ≠ y) (m n hx hy : Nat)
    (bounds : M.inside (corner p x y m n))
    (left : ∀ i ≤ m, (M.profile x).height (p.count x+i) ≤ hx)
    (right : ∀ j ≤ n, (M.profile y).height (p.count y+j) ≤ hy)
    (cap : hx+hy+(M.profile (third x y)).height (p.count (third x y)) ≤ M.cap) :
    ∀ i ≤ m, ∀ j ≤ n, M.safe (corner p x y i j) := by
  intro i hi j hj
  constructor
  · apply (inside_counts M _).mpr
    intro axis
    have high := (inside_counts M _).mp bounds axis
    rw [corner_count] at high ⊢
    have one : (if axis=y then j else 0) ≤ (if axis=y then n else 0) := by split <;> omega
    have two : (if axis=x then i else 0) ≤ (if axis=x then m else 0) := by split <;> omega
    omega
  · rw [corner_load M _ _ _ diff]
    have l := left i hi
    have r := right j hj
    omega

/-- The rectangle criterion from the two actual peak heights. The third axis
contributes its height at the current serial boundary. -/
theorem rectangle_iff_peaks (M : Model) (p : Progress) (x y : Axis) (diff : x ≠ y) (m n hx hy : Nat)
    (left : ∀ i ≤ m, (M.profile x).height (p.count x+i) ≤ hx)
    (right : ∀ j ≤ n, (M.profile y).height (p.count y+j) ≤ hy)
    (leftPeak : ∃ i ≤ m, (M.profile x).height (p.count x+i) = hx)
    (rightPeak : ∃ j ≤ n, (M.profile y).height (p.count y+j) = hy) :
    (∀ i ≤ m, ∀ j ≤ n, M.safe (corner p x y i j)) ↔
      M.inside (corner p x y m n) ∧ hx+hy+(M.profile (third x y)).height (p.count (third x y)) ≤ M.cap := by
  constructor
  · intro whole
    obtain ⟨i, hi, attained⟩ := leftPeak
    obtain ⟨j, hj, other⟩ := rightPeak
    have h := (whole i hi j hj).2
    rw [corner_load M p x y diff, attained, other] at h
    exact ⟨(whole m le_rfl n le_rfl).1, h⟩
  · exact fun ⟨bounds, cap⟩ => rectangle_safe M p x y diff m n hx hy bounds left right cap

/-- Final ordinal on an axis after serializing all packets whose peaks have
already happened at cut `k`. The zero candidate represents the initial boundary. -/
def Packets.boundary {M : Model} (pack : Packets M) (axis : Axis) (k : Nat) : Nat :=
  Nat.findGreatest (fun i => i = 0 ∨ pack.peak axis i ≤ k) (M.profile axis).length

private theorem boundary_limit {M : Model} (pack : Packets M) (axis : Axis) (k : Nat) :
    pack.boundary axis k ≤ (M.profile axis).length := Nat.findGreatest_le _

private theorem peak_before_boundary {M : Model} (pack : Packets M) (axis : Axis) (k i : Nat)
    (pos : 0 < i) (le : i ≤ pack.boundary axis k) : pack.peak axis i ≤ k := by
  have h := Nat.findGreatest_spec (P := fun j => j=0 ∨ pack.peak axis j ≤ k)
    (Nat.zero_le (M.profile axis).length) (Or.inl rfl)
  change pack.boundary axis k = 0 ∨ _ at h
  rcases h with zero | before
  · omega
  · exact (pack.ordered axis i _ pos le (boundary_limit pack axis k)).trans before

private theorem peak_after_boundary {M : Model} (pack : Packets M) (axis : Axis) (k i : Nat)
    (after : pack.boundary axis k < i) (bound : i ≤ (M.profile axis).length) : k < pack.peak axis i := by
  by_contra! already
  have small : i ≤ pack.boundary axis k := Nat.le_findGreatest bound (Or.inr already)
  omega

private theorem along_interval {a b : Nat} (le : a ≤ b) {P : Nat → Prop} (base : P a)
    (step : ∀ t, a ≤ t → t < b → P t → P (t+1)) : P b := by
  have go (n : Nat) (bound : a+n ≤ b) : P (a+n) := by
    induction n with
    | zero => simpa using base
    | succ n ih => exact step (a+n) (by omega) (by omega) (ih (by omega))
  simpa [Nat.add_sub_of_le le] using go (b-a) (by omega)

/-- Exact cost of retaining a partial packet. Between the real cut and its
serialized packet boundary every intervening unit has the same sign. -/
theorem boundary_height {M : Model} (pack : Packets M) (axis : Axis) (k : Nat)
    (inside : k ≤ (M.profile axis).length) :
    let s := pack.boundary axis k
    (M.profile axis).height k = (M.profile axis).height s + (k-s) + (s-k) := by
  intro s
  by_cases left : s ≤ k
  · have result : (M.profile axis).height k = (M.profile axis).height s + (k-s) := by
      apply along_interval left (P := fun t => (M.profile axis).height t = (M.profile axis).height s + (t-s)) (by simp)
      intro t low high ih
      have inRange : t+1 ≤ (M.profile axis).length := by omega
      have peak := peak_after_boundary pack axis k (t+1) (show s < t+1 by omega) inRange
      have eff := pack.phase ⟨axis, t+1⟩ ⟨Nat.zero_lt_succ t, inRange⟩
      change ((M.profile axis).height (t+1) : Int) - ((M.profile axis).height t : Int) =
        (if t+1 ≤ pack.peak axis (t+1) then 1 else -1) at eff
      rw [if_pos (by omega)] at eff
      omega
    omega
  · have right : k ≤ s := by omega
    have result : (M.profile axis).height k = (M.profile axis).height s + (s-k) := by
      apply along_interval right (P := fun t => (M.profile axis).height k = (M.profile axis).height t + (t-k)) (by simp)
      intro t low high ih
      have inRange : t+1 ≤ (M.profile axis).length := (show t+1 ≤ s by omega).trans (boundary_limit pack axis k)
      have peak := peak_before_boundary pack axis k (t+1) (by omega) (show t+1 ≤ s by omega)
      have eff := pack.phase ⟨axis, t+1⟩ ⟨Nat.zero_lt_succ t, inRange⟩
      change ((M.profile axis).height (t+1) : Int) - ((M.profile axis).height t : Int) =
        (if t+1 ≤ pack.peak axis (t+1) then 1 else -1) at eff
      rw [if_neg (by omega)] at eff
      omega
    omega

/-- A literal square at two peak events admits those absolute peak heights at
the *serialized* third-axis boundary. Positive residuals are carried forward. -/
theorem peak_square_budget {M : Model} (pack : Packets M) {p : Progress} {x y : Axis}
    (square : M.automaton.declared p x y)
    (leftPeak : pack.peak x (p.count x+1) = p.count x+1)
    (rightPeak : pack.peak y (p.count y+1) = p.count y+1) :
    (M.profile x).height (pack.peak x (p.count x+1)) + (M.profile y).height (pack.peak y (p.count y+1)) +
      (M.profile (third x y)).height (pack.boundary (third x y) (p.count (third x y))) ≤ M.cap := by
  obtain ⟨diff, base, _, _, top⟩ := M.declared_iff.mp square
  have remaining := (inside_counts M p).mp base.1 (third x y)
  have delta := boundary_height pack (third x y) _ remaining
  have load := top.2
  rw [load_axes M _ x y diff] at load
  simp only [Progress.count_advance_of_ne _ diff.symm, Progress.count_advance_same,
    Progress.count_advance_of_ne _ (third_ne x y diff).1.symm,
    Progress.count_advance_of_ne _ (third_ne x y diff).2.symm,
    Progress.count_advance_of_ne _ diff] at load
  rw [leftPeak, rightPeak]; omega

end Minerva.Experiments.RunKoszul.AdditiveHills

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.sort_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.sort_route

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.Actual.flips' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.Actual.flips

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.replay_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.replay_dominance

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.normalize

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.serial_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.serial_ordered

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.inversions_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.inversions_bound

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.expand_rectangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.expand_rectangle

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.rectangle_iff_peaks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.rectangle_iff_peaks

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.boundary_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.boundary_height

/-- info: 'Minerva.Experiments.RunKoszul.AdditiveHills.peak_square_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.AdditiveHills.peak_square_budget

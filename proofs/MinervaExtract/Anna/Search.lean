import Anna.Paths
import Anna.Budgets

/-! Exact two-pass selection. The interface below describes one call on
    one path. It makes no assumption about which path should be selected. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.paths anna.prefix Anna.Paths Anna.Budgets

namespace Anna.Search

abbrev Language := Bytes → Prop
abbrev Read := core.result.Result Std.Usize Stop

def Admits (w : Language) (input : Bytes) : Prop := ∃ xs, w xs ∧ input <+: xs

def Consumed (w : Language) (input : Bytes) : Prop := ∃ xs, w xs ∧ xs <+: input

def Strict (w : Language) (input : Bytes) : Prop :=
  ∃ xs, w xs ∧ input <+: xs ∧ input.length < xs.length

def Exact (w : Language) (input : Bytes) (answer : Prefix) : Prop :=
  (answer = .Whole ↔ w input) ∧ (answer = .Cut ↔ Strict w input) ∧
    (answer = .Foreign ↔ ¬ Admits w input)

/-- A field can stop before the end of its input. Only the outermost
    caller interprets unconsumed bytes as foreign. -/
def Reads (w : Language) (input : Bytes) : Read → Prop
  | .Ok n => ∃ xs, w xs ∧ xs <+: input ∧ xs.length = n.val
  | .Err .Cut => Strict w input
  | .Err .Foreign => ¬ Admits w input ∧ ¬ Consumed w input

theorem remaining (bytes : Slice Std.U8) (used : Std.Usize)
    (ok : used.val ≤ bytes.val.length) :
    ∃ sub, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      bytes { start := used } = Result.ok sub ∧ sub.val = bytes.val.drop used.val := by
  change ∃ sub, core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := used } bytes =
    Result.ok sub ∧ _
  rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index, if_pos ok]
  refine ⟨_, rfl, ?_⟩
  simp

/-- info: 'Anna.Search.remaining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms remaining

def Cat (a b : Language) : Language :=
  fun xs => ∃ x y, xs = x ++ y ∧ a x ∧ b y

def Free (w : Language) : Prop :=
  ∀ x y, w x → w y → x <+: y → x = y

theorem comparable {x y z : Bytes} (a : x <+: z) (b : y <+: z) :
    x <+: y ∨ y <+: x := by
  rcases le_total x.length y.length with h | h
  · exact .inl (List.prefix_of_prefix_length_le a b h)
  · exact .inr (List.prefix_of_prefix_length_le b a h)

/-- info: 'Anna.Search.comparable' does not depend on any axioms -/
#guard_msgs in
#print axioms comparable

theorem append_left {x y : Bytes} (z : Bytes) (pre : x <+: y) : z ++ x <+: z ++ y := by
  obtain ⟨u, rfl⟩ := pre
  exact ⟨u, List.append_assoc _ _ _⟩

/-- info: 'Anna.Search.append_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms append_left

theorem split_left {x y u v : Bytes} {a : Language}
    (free : Free a) (hx : a x) (hu : a u) (pre : x ++ y <+: u ++ v) :
    x = u ∧ y <+: v := by
  have first : x <+: x ++ y := ⟨y, rfl⟩
  have second : u <+: u ++ v := ⟨v, rfl⟩
  have eq : x = u := by
    rcases comparable (first.trans pre) second with h | h
    · exact free _ _ hx hu h
    · exact (free _ _ hu hx h).symm
  subst u
  obtain ⟨ys, e⟩ := pre
  rw [List.append_assoc] at e
  exact ⟨rfl, ys, List.append_cancel_left e⟩

/-- info: 'Anna.Search.split_left' depends on axioms: [propext] -/
#guard_msgs in
#print axioms split_left

def checks : Pass → Bool
  | .Locate => false
  | .Verify => true

def OnPath (layout : Layout) (v : Bool) (p cap : Nat) : Language :=
  fun xs => Encodes layout v p xs ∧ xs.length ≤ cap

def Values (layout : Layout) (cap : Nat) : Language :=
  fun xs => ∃ p, OnPath layout true p cap xs

/-- Local contract of a scan over a nonempty subinterval of one tag path. -/
def Scans {S : Type} (ops : Scan S) (s : S) (layout : Layout) (p : Std.U32) (size : Size) :=
  ∀ (pass : Pass) (budget : Size) (input : Slice Std.U8),
    size.min.val ≤ budget.min.val → budget.min.val ≤ budget.max.val →
    budget.max.val ≤ size.max.val →
    ∃ r, ops.scan s pass p budget input = ok r ∧
      Reads (fun xs => Encodes layout (checks pass) p.val xs ∧ Contains budget xs.length) input.val r

structure Bounded {S : Type} (ops : Scan S) (s : S) (layout : Layout) (count : Std.U32) : Prop where
  paths : ops.path_count s = ok count
  complete : ∀ p xs, Encodes layout true p xs → p < count.val
  path : ∀ p : Std.U32, p.val < count.val →
    ∃ size, ops.size_on s p = ok (.Ok size) ∧ size.min.val ≤ size.max.val ∧
      (∀ xs, Encodes layout true p.val xs → Contains size xs.length) ∧
      Scans ops s layout p size

private theorem free {layout : Layout} {cap : Nat} {x y : Bytes}
    (a : Values layout cap x) (b : Values layout cap y) (pre : x <+: y) : x = y := by
  obtain ⟨i, hx, _⟩ := a
  obtain ⟨j, hy, _⟩ := b
  exact (unique_encoding layout i j x y (erase _ _ _ hx) (erase _ _ _ hy) pre).2

private theorem rejected {w : Language} {input : Bytes} (no : ¬ Admits w input) :
    Exact w input .Foreign := by
  have notWhole : ¬ w input := fun h => no ⟨input, h, List.prefix_refl _⟩
  have notCut : ¬ Strict w input := by rintro ⟨x, h, p, _⟩; exact no ⟨x, h, p⟩
  simp [Exact, no, notWhole, notCut]

private theorem accepted {layout : Layout} {cap : Nat} {input : Bytes}
    (valid : Values layout cap input) : Exact (Values layout cap) input .Whole := by
  have yes : Admits (Values layout cap) input := ⟨input, valid, List.prefix_refl _⟩
  have no : ¬ Strict (Values layout cap) input := by
    rintro ⟨x, good, pre, lt⟩
    rw [free valid good pre] at lt
    omega
  simp [Exact, valid, yes, no]

private theorem partial_value {layout : Layout} {cap : Nat} {input : Bytes}
    (cut : Strict (Values layout cap) input) : Exact (Values layout cap) input .Cut := by
  obtain ⟨x, good, pre, lt⟩ := cut
  have no : ¬ Values layout cap input := by
    intro valid
    rw [free valid good pre] at lt
    omega
  have yes : Admits (Values layout cap) input := ⟨x, good, pre⟩
  have strict : Strict (Values layout cap) input := ⟨x, good, pre, lt⟩
  simp [Exact, no, yes, strict]

/-- A viable prefix on any path forces a viable verification on the
    selected path. A short read followed by junk rules out all paths. -/
theorem locate_agreement {layout : Layout} {p cap : Nat} {input : Bytes} {r : Read}
    (loc : Reads (OnPath layout false p cap) input r) (hit : r ≠ .Err .Foreign)
    (valid : Admits (Values layout cap) input) : Admits (OnPath layout true p cap) input := by
  obtain ⟨x, ⟨i, vx, _⟩, pre⟩ := valid
  cases r with
  | Err stop =>
    cases stop with
    | Foreign => exact (hit rfl).elim
    | Cut =>
      obtain ⟨y, ⟨ly, room⟩, py, _⟩ := loc
      obtain ⟨z, vz, pz, len⟩ := splice layout i p x y input vx ly pre py
      exact ⟨z, ⟨vz, len.le.trans room⟩, pz⟩
  | Ok n =>
    obtain ⟨y, ⟨ly, room⟩, py, _⟩ := loc
    obtain ⟨path, eq⟩ := unique_encoding layout p i y x ly (erase _ _ _ vx) (py.trans pre)
    subst i
    subst y
    exact ⟨x, ⟨vx, room⟩, pre⟩

/-- info: 'Anna.Search.locate_agreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms locate_agreement

/-- Once a path has been chosen, the extracted finish step returns the
    classification for the entire bounded language. -/
private theorem verified {layout : Layout} {p cap : Nat} {input : Slice Std.U8} {r : Read}
    (read : Reads (OnPath layout true p cap) input.val r)
    (selected : Admits (Values layout cap) input.val → Admits (OnPath layout true p cap) input.val) :
    ∃ answer, finish r input.len = ok answer ∧ Exact (Values layout cap) input.val answer := by
  cases r with
  | Err stop =>
    cases stop with
    | Foreign => exact ⟨_, rfl, rejected (fun h => read.1 (selected h))⟩
    | Cut =>
      obtain ⟨x, good, pre, lt⟩ := read
      exact ⟨_, rfl, partial_value ⟨x, ⟨p, good⟩, pre, lt⟩⟩
  | Ok n =>
    obtain ⟨x, good, pre, len⟩ := read
    have value : Values layout cap x := ⟨p, good⟩
    by_cases eq : n = input.len
    · have same := pre.eq_of_length (len.trans (by simp [eq]))
      exact ⟨_, by simp [finish, eq], accepted (same ▸ value)⟩
    · refine ⟨.Foreign, by simp [finish, eq], rejected ?_⟩
      rintro ⟨y, valid, py⟩
      have same := free value valid (pre.trans py)
      apply eq
      rw [UScalar.eq_equiv, Slice.len_val, ← len]
      rw [same] at pre ⊢
      exact Nat.le_antisymm pre.length_le py.length_le

private theorem clipped {S : Type} {ops : Scan S} {s : S} {layout : Layout}
    {path : Std.U32} {size : Size} (fits : ∀ xs, Encodes layout true path.val xs →
      Contains size xs.length) (scans : Scans ops s layout path size)
    (pass : Pass) (input : Slice Std.U8) (top cap : Std.Usize)
    (ord : size.min.val ≤ size.max.val) (lo : size.min.val ≤ cap.val)
    (clip : top.val = min size.max.val cap.val) :
    ∃ r, ops.scan s pass path { size with max := top } input = ok r ∧
      Reads (OnPath layout (checks pass) path.val cap.val) input.val r := by
  obtain ⟨r, run, read⟩ := scans pass { size with max := top } input le_rfl
    (by dsimp; omega) (by dsimp; omega)
  refine ⟨r, run, ?_⟩
  have same : (fun xs => Encodes layout (checks pass) path.val xs ∧
      Contains { size with max := top } xs.length) =
      OnPath layout (checks pass) path.val cap.val := by
    funext xs
    apply propext
    apply and_congr_right
    intro h
    have full : Contains size xs.length := by
      cases pass with
      | Verify => exact fits xs h
      | Locate =>
        obtain ⟨ys, good, len⟩ := fill layout path.val xs h
        rw [← len]
        exact fits ys good
    unfold Contains at *
    dsimp
    omega
  rwa [same] at read

/-- Classify every byte slice against all paths under the ceiling. The
    extracted loop examines at most count path sizes, and never needs a
    second verification even when the first verification rejects. -/
theorem within_exact {S : Type} (ops : Scan S) (s : S) (layout : Layout) (count : Std.U32)
    (good : Bounded ops s layout count) (input : Slice Std.U8) (cap : Std.Usize) :
    ∃ answer, within ops s input cap = ok answer ∧
      Exact (Values layout cap.val) input.val answer := by
  by_cases long : input.len > cap
  · have gt : cap.val < input.val.length := by simpa [gt_iff_lt, UScalar.lt_equiv] using long
    refine ⟨.Foreign, by simp [within, long], rejected ?_⟩
    rintro ⟨xs, ⟨p, _, le⟩, pre⟩
    exact gt.not_ge (pre.length_le.trans le)
  let inv := fun i : Std.U32 => i.val ≤ count.val ∧
    ∀ p, p < i.val → ¬ Admits (OnPath layout true p cap.val) input.val
  suffices run : within ops s input cap
      ⦃ result => Exact (Values layout cap.val) input.val result ⦄ from spec_imp_exists run
  simp only [within, long, ite_false, good.paths, bind_tc_ok, within_loop]
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => count.val - p.val)
  · rintro path ⟨le, seen⟩
    rw [within_loop.body]
    by_cases more : path < count
    · have lt := (UScalar.lt_equiv _ _).mp more
      obtain ⟨next, hn, nv⟩ := spec_imp_exists
        (UScalar.add_spec (x := path) (y := 1#u32) (by scalar_tac))
      have succ : next.val = path.val + 1 := by simpa using nv
      have skip (no : ¬ Admits (OnPath layout true path.val cap.val) input.val) :
          inv next ∧ count.val - next.val < count.val - path.val := by
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro p h
        by_cases prior : p < path.val
        · exact seen p prior
        rwa [show p = path.val by omega]
      obtain ⟨size, sizeRun, ord, fits, scans⟩ := good.path path lt
      simp only [more, ite_true, hn, sizeRun, bind_tc_ok]
      by_cases tooBig : size.min > cap
      · simp only [tooBig, ite_true, spec_ok]
        apply skip
        rintro ⟨xs, ⟨valid, room⟩, _⟩
        exact ((UScalar.lt_equiv _ _).mp tooBig).not_ge ((fits xs valid).1.trans room)
      by_cases tooSmall : input.len > size.max
      · simp only [tooBig, ite_false, tooSmall, ite_true, spec_ok]
        apply skip
        rintro ⟨xs, ⟨valid, _⟩, pre⟩
        have h := (UScalar.lt_equiv _ _).mp tooSmall
        rw [Slice.len_val] at h
        exact h.not_ge (pre.length_le.trans (fits xs valid).2)
      obtain ⟨top, topRun, topEq⟩ := spec_imp_exists
        (core.cmp.Ord.min.trait_default_Usize.spec size.max cap)
      have clip : top.val = min size.max.val cap.val := by simp [topEq]
      have lo : size.min.val ≤ cap.val := by simp [gt_iff_lt, UScalar.lt_equiv] at tooBig; omega
      obtain ⟨r, vr, verifiedRead⟩ := clipped fits scans .Verify input top cap ord lo clip
      simp only [tooBig, tooSmall, ite_false, topRun, bind_tc_ok]
      by_cases many : count > 1#u32
      · obtain ⟨loc, hr, read⟩ := clipped fits scans .Locate input top cap ord lo clip
        simp only [many, ite_true, hr, bind_tc_ok]
        by_cases miss : loc = .Err .Foreign
        · subst loc
          simp only [bind_tc_ok, ite_true, spec_ok]
          apply skip
          rintro ⟨xs, ⟨valid, room⟩, pre⟩
          exact read.1 ⟨xs, ⟨erase _ _ _ valid, room⟩, pre⟩
        obtain ⟨answer, done, exactResult⟩ := verified verifiedRead (locate_agreement read miss)
        rcases loc with _ | (_ | _) <;>
          first | exact (miss rfl).elim | simpa [vr, done, spec_ok] using exactResult
      · have single : count.val ≤ 1 := by simpa [gt_iff_lt, UScalar.lt_equiv] using many
        have selected : Admits (Values layout cap.val) input.val →
            Admits (OnPath layout true path.val cap.val) input.val := by
          rintro ⟨xs, ⟨p, valid⟩, pre⟩
          have h := good.complete p xs valid.1
          rw [show path.val = p by omega]
          exact ⟨xs, valid, pre⟩
        obtain ⟨answer, done, exactResult⟩ := verified verifiedRead selected
        simpa [many, vr, done, spec_ok] using exactResult
    · simp only [more, ite_false, spec_ok]
      apply rejected
      rintro ⟨xs, ⟨p, valid⟩, pre⟩
      have endAt := (UScalar.lt_equiv _ _).not.mp more
      have h := good.complete p xs valid.1
      exact seen p (by omega) ⟨xs, valid, pre⟩
  · simp [inv]

/-- info: 'Anna.Search.within_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within_exact

private theorem same {a b : Prefix} {w : Language} {xs : Bytes}
    (left : Exact w xs a) (right : Exact w xs b) : a = b := by
  symm
  cases a with
  | Whole => exact right.1.mpr (left.1.mp rfl)
  | Cut => exact right.2.1.mpr (left.2.1.mp rfl)
  | Foreign => exact right.2.2.mpr (left.2.2.mp rfl)

/-- Any non-foreign location can stand in for the entire search, even
    if verification later fails or detects unconsumed input. -/
theorem on_hit {S : Type} {ops : Scan S} {s : S} {layout : Layout} {count : Std.U32}
    (good : Bounded ops s layout count) (input : Slice Std.U8) (cap : Std.Usize)
    {path : Std.U32} (inside : path.val < count.val)
    {size : Size} (sizeOn : ops.size_on s path = ok (.Ok size))
    (lo : size.min.val ≤ cap.val) {top : Std.Usize} (clip : top.val = min size.max.val cap.val) :
    ∃ loc, ops.scan s .Locate path { size with max := top } input = ok loc ∧
      (loc ≠ .Err .Foreign → ∃ check answer,
        ops.scan s .Verify path { size with max := top } input = ok check ∧
        finish check input.len = ok answer ∧ within ops s input cap = ok answer ∧
        Exact (Values layout cap.val) input.val answer) := by
  obtain ⟨actual, computed, ordered, fits, scans⟩ := good.path path inside
  rw [sizeOn] at computed
  cases computed
  obtain ⟨loc, first, located⟩ := clipped fits scans .Locate input top cap ordered lo clip
  refine ⟨loc, first, ?_⟩
  intro hit
  obtain ⟨check, second, read⟩ := clipped fits scans .Verify input top cap ordered lo clip
  obtain ⟨answer, done, exact_⟩ := verified read (locate_agreement located hit)
  obtain ⟨other, run, correct⟩ := within_exact ops s layout count good input cap
  rw [same correct exact_] at run
  exact ⟨check, answer, second, done, run, exact_⟩

/-- info: 'Anna.Search.on_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_hit

end Anna.Search

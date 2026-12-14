import Minerva.Verification.DotAgreementExtract

/-! Distinguish authority to add evidence from authority to see a result. -/

open Aeneas Aeneas.Std Result

noncomputable section

namespace Minerva.Verification.DotAgreement.Permissions

open DotFunCausalMerge DeliveryProjection EffectTransport Extracted

local instance : LinearOrder Dot := dotOrder

abbrev Batch := List (Frame Std.U8)
abbrev Policy := Dot → Std.U8 → Prop

def Admitted (xs : Batch) : Prop := ∀ s ∈ xs, Valid s

/-- Every live binding in every submitted frame must be allowed. -/
def Legal (P : Policy) (xs : Batch) : Prop :=
  Admitted xs ∧ ∀ s ∈ xs, ∀ d v, lookup s d = some v → P d v

/-- These are the answers that a cache must preserve, including the initial read. -/
def Same (P : Policy) (a b : Book Std.U8) : Prop :=
  (∀ d, First a d ↔ First b d) ∧
    ∀ d, ClearBefore a d → ∀ v, P d v → ((a d).allows v ↔ (b d).allows v)

variable {P : Policy} {xs ys more : Batch} {a b : Book Std.U8}

private theorem answer (hx : Admitted xs) (hy : Admitted ys) :
    audit xs = audit ys ↔ ∀ d, First (collect xs) d ↔ First (collect ys) d := by
  obtain ⟨x, rx, left⟩ := audit_exact (xs := xs) (fun s hs => (hx s hs).1)
  obtain ⟨y, ry, right⟩ := audit_exact (xs := ys) (fun s hs => (hy s hs).1)
  simp only [summarize, trim_conflict] at left right
  simp only [rx, ry, Result.ok.injEq, ← left, ← right]
  exact ⟨by rintro rfl _; rfl, fun h => Option.ext fun d => h d⟩

private theorem before (same : Same P a b) (d : Dot) :
    ClearBefore a d ↔ ClearBefore b d := by
  simp only [before_iff, same.1]

private theorem swap (same : Same P a b) : Same P b a :=
  ⟨fun d => (same.1 d).symm,
    fun d h v allowed => (same.2 d ((before same d).mpr h) v allowed).symm⟩

private theorem live_legal (legal : Legal P more) {d : Dot} {v : Std.U8}
    (live : collect more d = .live v) : P d v := by
  induction more with
  | nil => contradiction
  | cons m ms ih =>
    rw [collect, combine, observe] at live
    cases found : lookup m d with
    | none =>
      rw [found] at live
      exact ih ⟨fun s mem => legal.1 s (List.mem_cons_of_mem m mem),
        fun s mem => legal.2 s (List.mem_cons_of_mem m mem)⟩ live
    | some w =>
      have ok := legal.2 m List.mem_cons_self d w found
      rw [found] at live
      cases collect ms d <;> simp [Cell.combine] at live
      all_goals grind

private theorem clash (same : Same P a b) (legal : Legal P more) {d : Dot}
    (clear : ClearBefore a d) :
    combine a (collect more) d = .conflict ↔ combine b (collect more) d = .conflict := by
  have clear' := (before same d).mp clear
  unfold combine
  cases found : collect more d with
  | empty =>
    have prior := same.1 d
    rw [First, First, and_iff_right clear, and_iff_right clear'] at prior
    have neutral (c : Cell Std.U8) : c.combine .empty = c := by cases c <;> rfl
    rwa [neutral, neutral]
  | conflict => cases a d <;> cases b d <;> simp [Cell.combine]
  | live v =>
    have test := same.2 d clear v (live_legal legal found)
    have check (c : Cell Std.U8) : c.combine (.live v) = .conflict ↔ ¬ c.allows v := by
      cases c <;> simp [Cell.combine, Cell.allows]
    rw [check, check, test]

private theorem transfer (same : Same P a b) (legal : Legal P more) {d : Dot}
    (first : First (combine a (collect more)) d) : First (combine b (collect more)) d := by
  have clear : ClearBefore a d := by
    intro e lt bad
    apply first.1 e lt
    rw [combine, bad]
    cases collect more e <;> rfl
  refine ⟨?_, (clash same legal clear).mp first.2⟩
  intro e lt bad
  have earlier : ClearBefore a e := fun q l => clear q (l.trans lt)
  exact first.1 e lt ((clash same legal earlier).mpr bad)

private theorem admit_append (hx : Admitted xs) (hy : Admitted ys) : Admitted (xs ++ ys) :=
  fun s h => (List.mem_append.mp h).elim (hx s) (hy s)

private theorem probe_legal {d : Dot} {v : Std.U8} (ok : P d v) : Legal P [probe d v] := by
  refine ⟨by simpa [Admitted] using probe_valid d v, ?_⟩
  intro s mem e w read
  obtain rfl := List.mem_singleton.mp mem
  rw [probe_read] at read
  split at read
  · subst e
    cases read
    exact ok
  · contradiction

/-- No multi-frame extension distinguishes more than the current answer
and the equality tests from permitted singleton stores. -/
theorem continuation_iff (P : Policy) (hx : Admitted xs) (hy : Admitted ys) :
    Same P (collect xs) (collect ys) ↔
      ∀ more, Legal P more → audit (xs ++ more) = audit (ys ++ more) := by
  constructor
  · intro same more legal
    apply (answer (admit_append hx legal.1) (admit_append hy legal.1)).mpr
    rw [collect_append, collect_append]
    exact fun _ => ⟨transfer same legal, transfer (swap same) legal⟩
  · intro agree
    have initial := (answer hx hy).mp (by simpa using agree [] (by simp [Legal, Admitted]))
    refine ⟨initial, ?_⟩
    intro d clear v allowed
    have clear' : ClearBefore (collect ys) d := by simpa only [before_iff, ← initial] using clear
    have legal := probe_legal allowed
    have test := (answer (admit_append hx legal.1) (admit_append hy legal.1)).mp (agree _ legal) d
    rw [collect_append, collect_append, singleton, first_single, first_single,
      and_iff_right clear, and_iff_right clear'] at test
    exact not_iff_not.mp test

/-- A release rule may show a conflict only when its dot is visible.
Every other answer, including a hidden conflict, appears blank. -/
def RedactionSafe (visible : Dot → Prop) : Prop :=
  ∀ xs ys, Admitted xs → Admitted ys →
    (∀ e, visible e → collect xs e = collect ys e) →
    ∀ d, visible d → (audit xs = ok (some d) ↔ audit ys = ok (some d))

private theorem reported (valid : Admitted xs) (d : Dot) :
    audit xs = ok (some d) ↔ First (collect xs) d := by
  obtain ⟨x, ret, found⟩ := audit_exact (xs := xs) (fun s hs => (valid s hs).1)
  rw [ret, Result.ok.injEq, found d, summarize, trim_conflict]

private def disagreement (d : Dot) : Batch := [probe d 0#u8, probe d 1#u8]

private theorem valid_pair (d : Dot) : Admitted (disagreement d) := by
  simp [Admitted, disagreement, probe_valid]

private theorem pair_read (d e : Dot) :
    collect (disagreement d) e = if e = d then .conflict else .empty := by
  by_cases same : e = d <;>
    simp [disagreement, collect, combine, observe, probe_read, same, Cell.combine,
      show (0#u8) ≠ 1#u8 by decide]

/-- An earlier hidden disagreement suppresses a visible report. Four
valid singleton stores suffice to witness every hole in the visible set. -/
theorem redaction_iff (visible : Dot → Prop) :
    RedactionSafe visible ↔ ∀ d, visible d → ∀ e, e < d → visible e := by
  constructor
  · intro safe d showD e lt
    by_contra hidden
    have same : ∀ q, visible q →
        collect (disagreement d) q = collect (disagreement e ++ disagreement d) q := by
      intro q showQ
      have ne : q ≠ e := fun eq => hidden (eq ▸ showQ)
      rw [collect_append, combine, pair_read e, if_neg ne]
      rfl
    have valid := admit_append (valid_pair e) (valid_pair d)
    have equiv := safe _ _ (valid_pair d) valid same d showD
    rw [reported (valid_pair d), reported valid] at equiv
    have first : First (collect (disagreement d)) d := by
      exact ⟨fun q l => by simp [pair_read, ne_of_lt l], by simp [pair_read]⟩
    apply (equiv.mp first).1 e lt
    simp [collect_append, combine, pair_read, ne_of_lt lt, Cell.combine]
  · intro closed xs ys hx hy same d showD
    rw [reported hx, reported hy, First, First, same d showD]
    have clear : ClearBefore (collect xs) d ↔ ClearBefore (collect ys) d := by
      unfold ClearBefore
      exact forall_congr' fun e => forall_congr' fun lt => by rw [same e (closed d showD e lt)]
    rw [clear]

/-- Audit-local projection. Reusing the context keeps coverage valid.
The projected frame must not be sent back as a causal update. -/
def project (keep : Dot → Bool) (s : Frame Std.U8) : Frame Std.U8 :=
  (⟨⟨s.1.entries.entries.filter (fun row => keep row.1)⟩⟩, s.2)

private theorem projected (keep : Dot → Bool) (hx : Admitted xs) :
    Admitted (xs.map (project keep)) := by
  intro t mem
  obtain ⟨s, member, rfl⟩ := List.mem_map.mp mem
  obtain ⟨ordered, canonical, covered⟩ := hx s member
  refine ⟨DotFunCausalMergeEntries.ordered_filter keep ordered, canonical, ?_⟩
  intro d live
  simp only [project, DotFunCausalMergeEntries.read_filter keep ordered] at live
  split at live
  · exact covered d live
  · contradiction

private theorem projected_read (keep : Dot → Bool) (hx : Admitted xs) (d : Dot) :
    collect (xs.map (project keep)) d = if keep d then collect xs d else .empty := by
  induction xs with
  | nil => simp [collect]
  | cons s ms ih =>
    have ordered := (hx s List.mem_cons_self).1
    rw [List.map_cons, collect, combine, ih (fun m h => hx m (List.mem_cons_of_mem s h))]
    cases selected : keep d <;>
      simp [collect, combine, observe, lookup, project, selected,
        DotFunCausalMergeEntries.read_filter keep ordered, Cell.combine]

/-- Filter before the generated scan. This reports the first visible
conflict for arbitrary visibility, independently of all hidden rows. -/
theorem project_iff (keep : Dot → Bool) (hx : Admitted xs) (d : Dot) :
    audit (xs.map (project keep)) = ok (some d) ↔
      keep d ∧ collect xs d = .conflict ∧
        ∀ e, e < d → keep e → collect xs e ≠ .conflict := by
  rw [reported (projected keep hx), First, ClearBefore]
  simp only [projected_read keep hx]
  by_cases showD : keep d <;> simp [showD]
  grind

theorem project_safe (keep : Dot → Bool) (hx : Admitted xs) (hy : Admitted ys)
    (agree : ∀ d, keep d → collect xs d = collect ys d) :
    audit (xs.map (project keep)) = audit (ys.map (project keep)) := by
  have same : collect (xs.map (project keep)) = collect (ys.map (project keep)) := by
    funext d
    rw [projected_read keep hx, projected_read keep hy]
    split
    · next h => exact agree d h
    · rfl
  exact (answer (projected keep hx) (projected keep hy)).mpr (by rw [same]; simp)

private theorem alternative {d : Dot}
    (rich : ∀ v w, v ≠ w → P d v ∨ P d w) (v : Std.U8) : ∃ w, P d w ∧ v ≠ w := by
  have two (u w : Std.U8) (u' : v ≠ u) (w' : v ≠ w) (ne : u ≠ w) :
      ∃ x, P d x ∧ v ≠ x :=
    (rich u w ne).elim (fun h => ⟨u, h, u'⟩) (fun h => ⟨w, h, w'⟩)
  by_cases zero : v = 0#u8
  · subst v
    exact two 1#u8 2#u8 (by decide) (by decide) (by decide)
  by_cases one : v = 1#u8
  · subst v
    exact two 0#u8 2#u8 (by decide) (by decide) (by decide)
  exact two 0#u8 1#u8 zero one (by decide)

private theorem recover {d : Dot} (rich : ∀ v w, v ≠ w → P d v ∨ P d w)
    (x y : Cell Std.U8) (status : x = .conflict ↔ y = .conflict)
    (tests : ∀ v, P d v → (x.allows v ↔ y.allows v)) : x = y := by
  cases x <;> cases y <;> simp_all only [Cell.allows, reduceCtorEq, iff_false,
    not_true_eq_false, Cell.live.injEq, true_or, false_or, true_iff, iff_true]
  · next v =>
    obtain ⟨w, ok, ne⟩ := alternative rich v
    exact ne (tests w ok)
  · next v =>
    obtain ⟨w, ok, ne⟩ := alternative rich v
    exact ne (tests w ok)
  · next u v =>
    by_contra ne
    rcases rich u v ne with ok | ok
    · exact ne ((tests u ok).mp rfl).symm
    · exact ne ((tests v ok).mpr rfl)

/-- Testing all but one byte at each dot still forces the full summary.
Omitting any two makes the corresponding singleton stores indistinguishable. -/
theorem recovery_iff (P : Policy) :
    (∀ xs ys, Admitted xs → Admitted ys →
      (∀ more, Legal P more → audit (xs ++ more) = audit (ys ++ more)) →
        summarize xs = summarize ys) ↔
    ∀ d v w, v ≠ w → P d v ∨ P d w := by
  constructor
  · intro full d v w ne
    by_contra! missing
    have valid (u) : Admitted [probe d u] := by simpa [Admitted] using probe_valid d u
    have same : Same P (collect [probe d v]) (collect [probe d w]) := by
      rw [singleton, singleton]
      constructor
      · intro e
        by_cases atD : e = d <;> simp [First, single, atD]
      · intro e _ u allowed
        by_cases atD : e = d
        · subst e
          have nv : v ≠ u := by rintro rfl; exact missing.1 allowed
          have nw : w ≠ u := by rintro rfl; exact missing.2 allowed
          simp [Cell.allows, single, nv, nw]
        · simp [single, atD]
    have eq := full _ _ (valid v) (valid w) ((continuation_iff P (valid v) (valid w)).mp same)
    have clear (u : Std.U8) : ClearBefore (single d u) d :=
      fun e lt => by simp [single, ne_of_lt lt]
    have result := congrFun eq d
    rw [summarize, summarize, singleton, singleton, trim, trim, if_pos (clear v),
      if_pos (clear w)] at result
    exact ne (by simpa [single] using result)
  · intro rich xs ys hx hy agreement
    have same := (continuation_iff P hx hy).mpr agreement
    apply trim_congr
    intro d clear
    apply recover (rich d) _ _ _ (same.2 d clear)
    have prior := same.1 d
    rwa [First, First, and_iff_right clear, and_iff_right ((before same d).mp clear)] at prior

end Minerva.Verification.DotAgreement.Permissions

/-- info: 'Minerva.Verification.DotAgreement.Permissions.continuation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Permissions.continuation_iff

/-- info: 'Minerva.Verification.DotAgreement.Permissions.redaction_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Permissions.redaction_iff

/-- info: 'Minerva.Verification.DotAgreement.Permissions.project_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Permissions.project_iff

/-- info: 'Minerva.Verification.DotAgreement.Permissions.project_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Permissions.project_safe

/-- info: 'Minerva.Verification.DotAgreement.Permissions.recovery_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Permissions.recovery_iff

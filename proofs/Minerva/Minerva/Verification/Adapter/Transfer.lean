/- An `Exact` verdict of the generated `adapter.validate` gives Theorem V exactness.

   `system i s` reads side `s` of instance `i` as a `Transition.OpenLanguage.System` over
   product ids: Letter rows give the labels `some a`, non-Letter rows give the silent
   label, the first `inputs` letters are inputs, and each state has the mark of its plant
   state. Its `Reach`, open language, and marked languages are those of `Semantics`.
   The monitor of anchor `a` is the H language: an input `x` is legal after `w` when H
   admits `w ++ [x]`.

   Under `Static`, the checker's receptiveness rule, and `CommonInputs`, both sides are
   `WellFormed` at every anchor. `CommonInputs` states that the two sides admit the same
   input extensions of each word; language equality gives it. The generic `Receptive`
   comes from the checker's rule and the cut check on H, and for C x T also from
   `CommonInputs`. The cut check gives `InputsAtCuts`, rank decrease gives silent
   progress, the finite row list gives finite branching, and the mark check gives marked
   terminals. `exact_of_languages` then gives `validate_exact`.

   For a `NonExact` verdict, `languages_of_exact` gives `validate_nonexact_not_exact`:
   for every common monitor under which both sides are `WellFormed`, exactness fails at
   the anchor. The verdict does not establish these premises.

   The generic reading puts the tables into `Transition.Adapter` over `ℕ`: `canonicalOf`,
   `plantOf`, `transducerOf`, and `anchorsOf`, with the total accessors of `Semantics`.
   Under `Static`, equality is a bisimulation between H and `canonicalOf`, and `Pid` is
   one between C x T over product ids and the generic product; both keep marks up to
   `toMark`. The premises of Theorem V and the languages transport along them, and
   `adapterExact_of_validate` gives `AdapterExact` from an `Exact` verdict. -/
import Minerva.Verification.Adapter.Proofs
import Minerva.Transition.Adapter
import Minerva.Integration.OpenLanguageSpine

open Aeneas Aeneas.Std Result

namespace Minerva.Verification.Adapter

open MinervaOrder.Spine Minerva.Transition Minerva.Integration.OpenLanguageSpine

/-- Side `s` of instance `i` as a system over product ids. -/
def system (i : Inst) (s : adapter.Side) : OpenLanguage.System ℕ ℕ adapter.Mark where
  lts := ⟨fun p l q => match l with
    | none => SilentStep i s p q
    | some a => LetterStep i s a p q⟩
  input a := a < i.alphabet.inputs.val
  mark := markOf i s

/-- The monitor of anchor `a`: an input is legal after `w` when H admits `w ++ [x]`. -/
def legal (i : Inst) (a : ℕ) (w : List ℕ) (x : ℕ) : Prop :=
  x < i.alphabet.inputs.val ∧ Open i .Canonical a (w ++ [x])

/-- At every anchor, H and C x T admit the same input extensions of each word. This is the
part of `LanguagesEqual` that `wellFormed` uses. -/
def CommonInputs (i : Inst) : Prop :=
  ∀ a < i.anchors.val.length, ∀ w x, x < i.alphabet.inputs.val →
    (Open i .Canonical a (w ++ [x]) ↔ Open i .Candidate a (w ++ [x]))

variable {i : Inst} {s : adapter.Side}

/-! ## The two readings agree -/

theorem reach_iff {st p : ℕ} {w : List ℕ} : (system i s).Reach st w p ↔ Reach i s st w p := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | silent _ hs ih => exact .silent ih hs
    | letter _ hs ih => exact .letter ih hs
  · intro h
    induction h with
    | nil => exact .nil
    | silent _ hs ih => exact .silent ih hs
    | letter _ hs ih => exact .letter ih hs

theorem open_iff {a : ℕ} {w : List ℕ} :
    (system i s).Open (start i s a) w ↔ Open i s a w := by
  simp only [OpenLanguage.System.Open, Open, reach_iff]

/-- A row of the state of `p` gives a step: Letter rows on their letter, and every other
row silently. -/
theorem step_of_row {p : ℕ} {r : adapter.Row} (hr : r ∈ (plant s i).rows.val)
    (hsrc : r.source.val = stateOf (mems s i) p) : ∃ l q, (system i s).lts.step p l q := by
  cases hk : r.kind with
  | Letter l t =>
    exact ⟨some l.val, _, r, hr, hsrc, t.val, by simp [hk, letterTarget], rfl⟩
  | Silent t => exact ⟨none, _, r, hr, hsrc, by rw [hk]; rfl⟩
  | Observe d t => exact ⟨none, _, r, hr, hsrc, by rw [hk]; rfl⟩
  | Choose v z ts => exact ⟨none, _, r, hr, hsrc, by rw [hk]; rfl⟩
  | Receipt d t => exact ⟨none, _, r, hr, hsrc, by rw [hk]; rfl⟩

theorem terminal_iff {p : ℕ} : (system i s).lts.Terminal p ↔ Terminal i s p := by
  constructor
  · intro h r hr hsrc
    obtain ⟨l, q, hs⟩ := step_of_row hr hsrc
    exact h l q hs
  · rintro h (_ | a) q ⟨r, hr, hsrc, -⟩ <;> exact h r hr hsrc

theorem marked_iff {a : ℕ} {w : List ℕ} {m : adapter.Mark} :
    (system i s).Marked (start i s a) w m ↔ Marked i s a w m := by
  simp only [OpenLanguage.System.Marked, Marked, reach_iff, terminal_iff]
  rfl

theorem quiescent_iff_system {p : ℕ} : (system i s).Quiescent p ↔ Quiescent i s p := by
  constructor
  · intro h r hr hsrc
    cases hk : r.kind with
    | Letter l t => rfl
    | Silent t => exact absurd ⟨r, hr, hsrc, by rw [hk]; rfl⟩ (h _)
    | Observe d t => exact absurd ⟨r, hr, hsrc, by rw [hk]; rfl⟩ (h _)
    | Choose v z ts => exact absurd ⟨r, hr, hsrc, by rw [hk]; rfl⟩ (h _)
    | Receipt d t => exact absurd ⟨r, hr, hsrc, by rw [hk]; rfl⟩ (h _)
  · rintro h q ⟨r, hr, hsrc, ht⟩
    have hl := h r hr hsrc
    revert ht hl
    cases r.kind with
    | Letter l t => intro ht _; simp [silentTarget] at ht
    | _ => intro _ hl; simp [isLetter] at hl

theorem languagesEqual_iff : LanguagesEqual i ↔ ∀ a < i.anchors.val.length,
    OpenLanguage.OpenLanguagesEqual (system i .Canonical) (start i .Canonical a)
        (system i .Candidate) (start i .Candidate a) ∧
      OpenLanguage.MarkedLanguagesEqual (system i .Canonical) (start i .Canonical a)
        (system i .Candidate) (start i .Candidate a) := by
  simp only [LanguagesEqual, OpenLanguage.OpenLanguagesEqual,
    OpenLanguage.MarkedLanguagesEqual, open_iff, marked_iff]
  exact forall₂_congr fun _ _ => ⟨fun h => ⟨fun w => (h w).1, fun w m => (h w).2 m⟩,
    fun h w => ⟨h.1 w, h.2 w⟩⟩

theorem commonInputs_of_languagesEqual (h : LanguagesEqual i) : CommonInputs i :=
  fun a ha w x _ => (h a ha (w ++ [x])).1

/-! ## The premises of Theorem V -/

/-- The cut check: a state that enables an input is quiescent. -/
theorem quiescent_of_input (hs : Static i) {p x : ℕ} (hx : x < i.alphabet.inputs.val)
    (h : Enables i s p x) : Quiescent i s p := by
  obtain ⟨_, r, hr, hsrc, t, ht, -⟩ := h
  intro r' hr' hsrc'
  revert ht
  cases hk : r.kind with
  | Letter l t' =>
    intro ht
    simp only [letterTarget] at ht
    split at ht
    · rename_i hl
      exact hs.cuts s r hr l t' hk (hl ▸ hx) r' hr' (hsrc'.trans hsrc.symm)
    · cases ht
  | _ => intro ht; simp [letterTarget] at ht

/-- Every silent run is finite: the rank decreases along non-Letter steps. -/
theorem silent_acc (hs : Static i) (p : ℕ) : (system i s).silent.MustComplete p := by
  suffices key : ∀ n p, rankOf (plant s i) (stateOf (mems s i) p) < n →
      (system i s).silent.MustComplete p from key _ p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro p hp; exact absurd hp (Nat.not_lt_zero _)
  | succ n ih =>
    intro p hp
    exact Acc.intro _ fun q ⟨_, hq⟩ => ih q (by have := silent_rank hs hq; omega)

/-- Each label leaves a state for finitely many states: each row gives at most one. -/
theorem finite_branching (p : ℕ) (l : Option ℕ) :
    Set.Finite {q | (system i s).lts.step p l q} := by
  let f : adapter.Row → Option ℕ := fun r =>
    if r.source.val = stateOf (mems s i) p then
      match l with
      | none => silentTarget i (mems s i) r.kind (memOf (mems s i) p)
      | some a => (letterTarget a r.kind).map fun t => pid (mems s i) t (memOf (mems s i) p)
    else none
  refine (List.finite_toSet ((plant s i).rows.val.filterMap f)).subset fun q hq => ?_
  cases l with
  | none =>
    obtain ⟨r, hr, hsrc, ht⟩ := hq
    exact List.mem_filterMap.mpr ⟨r, hr, by simp only [f, if_pos hsrc, ht]⟩
  | some a =>
    obtain ⟨r, hr, hsrc, t, ht, rfl⟩ := hq
    exact List.mem_filterMap.mpr ⟨r, hr, by simp only [f, if_pos hsrc, ht, Option.map_some]⟩

/-- Under the static checks, the checker's receptiveness rule, and `CommonInputs`, each
side is well formed at each anchor for the monitor of that anchor. -/
theorem wellFormed (hs : Static i) (hr : Receptive i) (hc : CommonInputs i) {a : ℕ}
    (ha : a < i.anchors.val.length) (s : adapter.Side) :
    (system i s).WellFormed (legal i a) (start i s a) := by
  have hopen : ∀ w x, x < i.alphabet.inputs.val →
      (Open i .Canonical a (w ++ [x]) ↔ Open i s a (w ++ [x])) := fun w x hx => by
    cases s
    · exact Iff.rfl
    · exact hc a ha w x hx
  refine ⟨?_, ?_, fun _ p _ => silent_acc hs p, fun _ p _ l => finite_branching p l, ?_⟩
  · intro w p hp hq x
    rw [reach_iff] at hp
    rw [quiescent_iff_system] at hq
    constructor
    · rintro ⟨hx, hw⟩
      obtain ⟨q, hq'⟩ := (hopen _ _ hx).mp hw
      obtain ⟨p', hp', hen⟩ := (reach_iff.mpr hq').last
      have hp'' := reach_iff.mp hp'
      have hqp := quiescent_of_input hs hx hen
      exact ⟨hx, (hr a ha s w p p' hp hp'' hq hqp x hx).mpr hen⟩
    · rintro ⟨hx, q, hen⟩
      exact ⟨hx, (hopen _ _ hx).mpr ⟨q, .letter hp hen⟩⟩
  · intro w p _ x hx hen
    exact quiescent_iff_system.mpr (quiescent_of_input hs hx hen)
  · intro w p hp ht
    have hc := reach_inRange hs ha s p (reach_iff.mp hp)
    exact (hs.marks s _ hc).mp (terminal_iff.mp ht)

/-! ## Exactness -/

/-- An `Exact` verdict gives Theorem V exactness at every anchor: under every
context over the H monitor of that anchor, H and C x T have the same finite and infinite
outcomes. -/
theorem validate_exact (i : Inst) (h : adapter.validate i = ok .Exact) :
    ∀ a < i.anchors.val.length, Exactness.Exact (legal i a) (system i .Canonical)
      (start i .Canonical a) (system i .Candidate) (start i .Candidate a) := by
  obtain ⟨hs, hr, hl⟩ := validate_sound i h
  intro a ha
  obtain ⟨ho, hm⟩ := languagesEqual_iff.mp hl a ha
  have hc := commonInputs_of_languagesEqual hl
  exact Exactness.exact_of_languages (wellFormed hs hr hc ha .Canonical)
    (wellFormed hs hr hc ha .Candidate) (fun _ => Iff.rfl) ho hm

/-! ## Non-exactness -/

/-- A distinguishing word and mismatch at anchor `a` refute equal open and marked languages
of the two systems at `a`. -/
theorem not_languagesEqual_of_distinguishes {a : ℕ} {w : List ℕ} {m : adapter.Mismatch}
    (hd : Distinguishes i a w m) :
    ¬ (OpenLanguage.OpenLanguagesEqual (system i .Canonical) (start i .Canonical a)
        (system i .Candidate) (start i .Candidate a) ∧
      OpenLanguage.MarkedLanguagesEqual (system i .Canonical) (start i .Canonical a)
        (system i .Candidate) (start i .Candidate a)) := by
  rintro ⟨ho, hm⟩
  cases m with
  | Letter l s =>
    obtain ⟨-, -, hin, hout⟩ := hd
    have h := ho (w ++ [l.val])
    rw [open_iff, open_iff] at h
    cases s
    · exact hout (h.mp hin)
    · exact hout (h.mpr hin)
  | Mark mk s =>
    obtain ⟨-, -, hin, hout⟩ := hd
    have h := hm w mk
    rw [marked_iff, marked_iff] at h
    cases s
    · exact hout (h.mp hin)
    · exact hout (h.mpr hin)

/-- A `NonExact` verdict refutes exactness at its anchor for every common monitor `legal`
under which both sides are well formed at that anchor. Exactness would give equal open
and marked languages there (`languages_of_exact`, over the unbounded context class), and
the witness word and mismatch refute them. The verdict does not establish the two
`WellFormed` hypotheses. -/
theorem validate_nonexact_not_exact (i : Inst) {a : Std.Usize} {w : alloc.vec.Vec Std.U16}
    {m : adapter.Mismatch} (h : adapter.validate i = ok (.NonExact a w m))
    {legal : List ℕ → ℕ → Prop}
    (hH : (system i .Canonical).WellFormed legal (start i .Canonical a.val))
    (hC : (system i .Candidate).WellFormed legal (start i .Candidate a.val)) :
    ¬ Exactness.Exact legal (system i .Canonical) (start i .Canonical a.val)
      (system i .Candidate) (start i .Candidate a.val) := fun hx =>
  not_languagesEqual_of_distinguishes (validate_nonexact i a w m h).2.2
    (Exactness.languages_of_exact hH hC hx)

/-- A `NonExact` verdict refutes exactness for the H monitor of its anchor when the instance
meets the checker's receptiveness rule and `CommonInputs`; `wellFormed` then gives both
premises of `validate_nonexact_not_exact`. The two are hypotheses because the verdict
establishes neither. The search stops at the first failing pair, so it does not check
receptiveness at later pairs. A mismatch on an input letter refutes `CommonInputs`
(`validate_nonexact_input`). -/
theorem validate_nonexact_not_exact_canonical (i : Inst) {a : Std.Usize}
    {w : alloc.vec.Vec Std.U16} {m : adapter.Mismatch}
    (h : adapter.validate i = ok (.NonExact a w m)) (hr : Receptive i) (hc : CommonInputs i) :
    ¬ Exactness.Exact (legal i a.val) (system i .Canonical) (start i .Canonical a.val)
      (system i .Candidate) (start i .Candidate a.val) := by
  obtain ⟨hs, ha, -⟩ := validate_nonexact i a w m h
  exact validate_nonexact_not_exact i h (wellFormed hs hr hc ha .Canonical)
    (wellFormed hs hr hc ha .Candidate)

/-- A `NonExact` verdict whose mismatch is an input letter refutes `CommonInputs`: after the
common word, the input extends the word on one side only. -/
theorem validate_nonexact_input (i : Inst) {a : Std.Usize} {w : alloc.vec.Vec Std.U16}
    {l : Std.U16} {s : adapter.Side} (h : adapter.validate i = ok (.NonExact a w (.Letter l s)))
    (hl : l.val < i.alphabet.inputs.val) : ¬ CommonInputs i := by
  intro hc
  obtain ⟨-, ha, -, -, hin, hout⟩ := validate_nonexact i a w _ h
  have h' := hc a.val ha (w.val.map (·.val)) l.val hl
  cases s
  · exact hout (h'.mp hin)
  · exact hout (h'.mpr hin)

/-! ## The generic product -/

/-- The generic mark of a generated mark. -/
def toMark : adapter.Mark → Transition.Adapter.Mark
  | .Success => .Success
  | .Deadlock => .Deadlock
  | .BlockedPending => .BlockedPending

/-- The inputs of instance `i`: the letters below `inputs`. -/
def inputOf (i : Inst) (a : ℕ) : Prop := a < i.alphabet.inputs.val

/-- H as a generic canonical plant over `ℕ`: Letter rows give letter steps and Silent rows
give silent steps. A state has the mark of its endpoint entry. -/
def canonicalOf (i : Inst) : Transition.Adapter.Canonical ℕ ℕ where
  letter c a c' := ∃ r ∈ i.canonical.rows.val, r.source.val = c ∧
    letterTarget a r.kind = some c'
  silent c c' := ∃ r ∈ i.canonical.rows.val, r.source.val = c ∧
    ∃ t, r.kind = .Silent t ∧ t.val = c'
  mark c := (i.canonical.endpoint.val.getD c none).map toMark

/-- C as a generic candidate plant over `ℕ`: each row kind gives its relation. A Choose row
gives the targets `u ↦ ts[u]`, read with the default `0` out of range. -/
def plantOf (i : Inst) : Transition.Adapter.Plant ℕ ℕ ℕ ℕ ℕ ℕ ℕ where
  letter c a c' := ∃ r ∈ i.candidate.rows.val, r.source.val = c ∧
    letterTarget a r.kind = some c'
  silent c c' := ∃ r ∈ i.candidate.rows.val, r.source.val = c ∧
    ∃ t, r.kind = .Silent t ∧ t.val = c'
  observe c d c' := ∃ r ∈ i.candidate.rows.val, r.source.val = c ∧
    ∃ d' t, r.kind = .Observe d' t ∧ d'.val = d ∧ t.val = c'
  choose c v z ts := ∃ r ∈ i.candidate.rows.val, r.source.val = c ∧
    ∃ v' z' ts', r.kind = .Choose v' z' ts' ∧ v'.val = v ∧ z'.val = z ∧
      ts = fun u => (ts'.val.getD u 0#u16).val
  receipt c d c' := ∃ r ∈ i.candidate.rows.val, r.source.val = c ∧
    ∃ d' t, r.kind = .Receipt d' t ∧ d'.val = d ∧ t.val = c'
  mark c := (i.candidate.endpoint.val.getD c none).map toMark

/-- The pick of the Choose table at memory `m`, view `v`, and private value `z`. -/
def pickOf (i : Inst) (m v z : ℕ) : adapter.Pick :=
  i.adapter.choose.val.getD ((m * i.alphabet.views.val + v) * i.alphabet.privates.val + z) noPick

/-- T as a generic transducer over `ℕ`. The tables are read as `silentTarget` reads them,
with the defaults `0` and `noPick` out of range. -/
def transducerOf (i : Inst) : Transition.Adapter.Transducer ℕ ℕ ℕ ℕ ℕ ℕ ℕ where
  init v := (i.adapter.init.val.getD v 0#u16).val
  observe m d := (i.adapter.observe.val.getD (m * i.alphabet.deliveries.val + d) 0#u16).val
  choose m v z := ((pickOf i m v z).encoding.val, (pickOf i m v z).next.val)
  receipt m r := (i.adapter.receipt.val.getD (m * i.alphabet.receipts.val + r) 0#u16).val

/-- Anchor `a` as a generic anchor. -/
def anchorOf (i : Inst) (a : ℕ) : Transition.Adapter.Anchor ℕ ℕ ℕ :=
  ⟨(i.anchors.val.getD a noAnchor).canonical.val, (i.anchors.val.getD a noAnchor).candidate.val,
    (i.anchors.val.getD a noAnchor).initial_view.val⟩

/-- The anchors in range as generic anchors. -/
def anchorsOf (i : Inst) : Set (Transition.Adapter.Anchor ℕ ℕ ℕ) :=
  {x | ∃ a < i.anchors.val.length, x = anchorOf i a}

/-- The H monitor of a generic anchor `x`: an input `l` is legal after `w` when H admits
`w ++ [l]` from the H state of `x`. At `anchorOf i a` it is `legal i a`. -/
def legalOf (i : Inst) (x : Transition.Adapter.Anchor ℕ ℕ ℕ) (w : List ℕ) (l : ℕ) :
    Prop :=
  l < i.alphabet.inputs.val ∧ ∃ p, Reach i .Canonical x.canonical (w ++ [l]) p

/-- A product id read as its plant state and memory, with the memory in range. -/
def Pid (i : Inst) (p : ℕ) (q : ℕ × ℕ) : Prop :=
  p = pid (mems .Candidate i) q.1 q.2 ∧ q.2 < mems .Candidate i

theorem legalOf_anchorOf (a : ℕ) : legalOf i (anchorOf i a) = legal i a := rfl

theorem start_canonical (a : ℕ) : start i .Canonical a = (anchorOf i a).canonical := rfl

theorem getD_lt {l : List Std.U16} {k : ℕ} (hk : 0 < k) (h : ∀ e ∈ l, e.val < k) (j : ℕ) :
    (l.getD j 0#u16).val < k := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : l[j]? with
  | none => simpa using hk
  | some e => exact h e (List.mem_of_getElem? hg)

theorem pick_lt (hs : Static i) (m v z : ℕ) : (pickOf i m v z).next.val < mems .Candidate i := by
  unfold pickOf
  rw [List.getD_eq_getElem?_getD]
  cases hg :
      i.adapter.choose.val[(m * i.alphabet.views.val + v) * i.alphabet.privates.val + z]? with
  | none => simpa [noPick, mems] using hs.memories
  | some e => exact (hs.choose_entries e (List.mem_of_getElem? hg)).2

theorem start_candidate (hs : Static i) (a : ℕ) :
    Pid i (start i .Candidate a) ((anchorOf i a).start (transducerOf i)) :=
  ⟨rfl, getD_lt hs.memories hs.init_entries _⟩

/-! ## H against the generic canonical system -/

theorem canonical_step_iff (hs : Static i) {p q : ℕ} : ∀ {l : Option ℕ},
    (system i .Canonical).lts.step p l q ↔ ((canonicalOf i).system (inputOf i)).lts.step p l q
  | none => by
    show SilentStep i .Canonical p q ↔
      ∃ r ∈ i.canonical.rows.val, r.source.val = p ∧ ∃ t, r.kind = .Silent t ∧ t.val = q
    simp only [SilentStep, plant, mems, stateOf, memOf, Nat.div_one, Nat.mod_one]
    constructor
    · rintro ⟨r, hr, hsrc, ht⟩
      refine ⟨r, hr, hsrc, ?_⟩
      have hok := (hs.rows .Canonical r hr).2
      revert ht hok
      cases r.kind with
      | Letter _ _ => intro ht; simp [silentTarget] at ht
      | Silent t =>
        intro ht _
        simp only [silentTarget, pid, Option.some_inj] at ht
        exact ⟨t, rfl, by omega⟩
      | Observe _ _ => intro _ hok; cases hok.1
      | Choose _ _ _ => intro _ hok; cases hok.1
      | Receipt _ _ => intro _ hok; cases hok.1
    · rintro ⟨r, hr, hsrc, t, hk, rfl⟩
      exact ⟨r, hr, hsrc, by rw [hk]; simp [silentTarget, pid]⟩
  | some a => by
    show LetterStep i .Canonical a p q ↔
      ∃ r ∈ i.canonical.rows.val, r.source.val = p ∧ letterTarget a r.kind = some q
    simp only [LetterStep, plant, mems, stateOf, memOf, pid, Nat.div_one, Nat.mod_one,
      Nat.mul_one, Nat.add_zero]
    constructor
    · rintro ⟨r, hr, hsrc, t, ht, rfl⟩
      exact ⟨r, hr, hsrc, ht⟩
    · rintro ⟨r, hr, hsrc, ht⟩
      exact ⟨r, hr, hsrc, q, ht, rfl⟩

/-- Under `Static`, H and its generic reading have the same steps, so equality is a
bisimulation. Without `Static`, an Observe, Choose, or Receipt row of H moves H silently but
has no generic reading. -/
theorem canonical_bisimulation (hs : Static i) :
    Bisimulation (system i .Canonical).lts ((canonicalOf i).system (inputOf i)).lts Eq :=
  ⟨fun _ _ hpq _ p' hstep => ⟨p', hpq ▸ (canonical_step_iff hs).mp hstep, rfl⟩,
    fun _ _ hqp _ q' hstep => ⟨q', hqp ▸ (canonical_step_iff hs).mpr hstep, rfl⟩⟩

theorem canonical_mark (p : ℕ) :
    ((system i .Canonical).mark p).map toMark = ((canonicalOf i).system (inputOf i)).mark p := by
  simp [system, markOf, plant, mems, stateOf, canonicalOf, Transition.Adapter.Canonical.system]

/-! ## C x T against the generic product -/

/-- Under `Static`, `Pid` is a bisimulation between C x T over product ids and the generic
product. Every memory that a table returns is below `memories`, so `pid`, `stateOf`, and
`memOf` round trip. Without `Static`, a table entry at or above `memories` moves the product id
to another plant state, and the generic product keeps the plant state. -/
theorem candidate_bisimulation (hs : Static i) :
    Bisimulation (system i .Candidate).lts
      (Transition.Adapter.product (inputOf i) (plantOf i) (transducerOf i)).lts (Pid i) := by
  have hk := hs.memories
  constructor
  · rintro p ⟨c, m⟩ ⟨hp, hm⟩ l p' hstep
    simp only at hp hm
    subst hp
    cases l with
    | none =>
      obtain ⟨r, hr, hsrc, ht⟩ := hstep
      rw [stateOf_pid hm] at hsrc
      rw [memOf_pid hm] at ht
      revert ht
      cases hkd : r.kind with
      | Letter _ _ => intro ht; simp [silentTarget] at ht
      | Silent t =>
        intro ht
        simp only [silentTarget, Option.some_inj] at ht
        subst ht
        exact ⟨(t.val, m), Or.inl ⟨⟨r, hr, hsrc, t, hkd, rfl⟩, rfl⟩, rfl, hm⟩
      | Observe d t =>
        intro ht
        simp only [silentTarget, Option.some_inj] at ht
        subst ht
        exact ⟨(t.val, (transducerOf i).observe m d.val),
          Or.inr (Or.inl ⟨d.val, ⟨r, hr, hsrc, d, t, hkd, rfl, rfl⟩, rfl⟩), rfl,
          getD_lt hk hs.observe_entries _⟩
      | Choose v z ts =>
        intro ht
        simp only [silentTarget, Option.some_inj] at ht
        subst ht
        exact ⟨((ts.val.getD (pickOf i m v.val z.val).encoding.val 0#u16).val,
            (pickOf i m v.val z.val).next.val),
          Or.inr (Or.inr (Or.inl ⟨v.val, z.val, fun u => (ts.val.getD u 0#u16).val,
            ⟨r, hr, hsrc, v, z, ts, hkd, rfl, rfl, rfl⟩, rfl, rfl⟩)), rfl, pick_lt hs _ _ _⟩
      | Receipt d t =>
        intro ht
        simp only [silentTarget, Option.some_inj] at ht
        subst ht
        exact ⟨(t.val, (transducerOf i).receipt m d.val),
          Or.inr (Or.inr (Or.inr ⟨d.val, ⟨r, hr, hsrc, d, t, hkd, rfl, rfl⟩, rfl⟩)), rfl,
          getD_lt hk hs.receipt_entries _⟩
    | some a =>
      obtain ⟨r, hr, hsrc, t, ht, rfl⟩ := hstep
      rw [stateOf_pid hm] at hsrc
      exact ⟨(t, m), ⟨⟨r, hr, hsrc, ht⟩, rfl⟩, by rw [memOf_pid hm], hm⟩
  · rintro ⟨c, m⟩ p ⟨hp, hm⟩ l ⟨c', m'⟩ hstep
    simp only at hp hm
    subst hp
    cases l with
    | none =>
      rcases hstep with ⟨⟨r, hr, hsrc, t, hkd, rfl⟩, hmm⟩ |
          ⟨d, ⟨r, hr, hsrc, d', t, hkd, rfl, rfl⟩, hmm⟩ |
          ⟨v, z, ts, ⟨r, hr, hsrc, v', z', ts', hkd, rfl, rfl, rfl⟩, hcc, hmm⟩ |
          ⟨d, ⟨r, hr, hsrc, d', t, hkd, rfl, rfl⟩, hmm⟩
      · simp only at hmm
        subst hmm
        refine ⟨_, ⟨r, hr, by rw [stateOf_pid hm]; exact hsrc, ?_⟩, rfl, hm⟩
        rw [hkd, memOf_pid hm]
        rfl
      · simp only at hmm
        subst hmm
        refine ⟨_, ⟨r, hr, by rw [stateOf_pid hm]; exact hsrc, ?_⟩, rfl,
          getD_lt hk hs.observe_entries _⟩
        rw [hkd, memOf_pid hm]
        rfl
      · simp only at hcc hmm
        subst hcc hmm
        refine ⟨_, ⟨r, hr, by rw [stateOf_pid hm]; exact hsrc, ?_⟩, rfl, pick_lt hs _ _ _⟩
        rw [hkd, memOf_pid hm]
        rfl
      · simp only at hmm
        subst hmm
        refine ⟨_, ⟨r, hr, by rw [stateOf_pid hm]; exact hsrc, ?_⟩, rfl,
          getD_lt hk hs.receipt_entries _⟩
        rw [hkd, memOf_pid hm]
        rfl
    | some a =>
      obtain ⟨⟨r, hr, hsrc, ht⟩, hmm⟩ := hstep
      simp only at hmm
      subst hmm
      exact ⟨_, ⟨r, hr, by rw [stateOf_pid hm]; exact hsrc, c', ht, by rw [memOf_pid hm]⟩,
        rfl, hm⟩

theorem candidate_mark {p : ℕ} {q : ℕ × ℕ} (h : Pid i p q) :
    ((system i .Candidate).mark p).map toMark =
      (Transition.Adapter.product (inputOf i) (plantOf i) (transducerOf i)).mark q := by
  obtain ⟨rfl, hm⟩ := h
  simp [system, markOf, plant, stateOf_pid hm, plantOf, Transition.Adapter.product]


/-! ## Exactness of the generic product -/

/-- The generic H system at an anchor is well formed for its monitor. -/
theorem canonical_wellFormed (hs : Static i) (hr : Receptive i) (hc : CommonInputs i) {a : ℕ}
    (ha : a < i.anchors.val.length) :
    ((canonicalOf i).system (inputOf i)).WellFormed (legalOf i (anchorOf i a))
      (anchorOf i a).canonical :=
  wellFormed_of_bisimulation (canonical_bisimulation hs) (fun _ => Iff.rfl)
    (fun p q hpq h => by rw [← hpq, ← canonical_mark, Option.isSome_map]; exact h)
    (start_canonical a) (wellFormed hs hr hc ha .Canonical)
    (finiteBranching_of_bisimulation (canonical_bisimulation hs) id (fun _ _ h => h.symm)
      (start_canonical a) (wellFormed hs hr hc ha .Canonical).branching)

/-- The generic product at an anchor is well formed for the H monitor of the anchor. -/
theorem product_wellFormed (hs : Static i) (hr : Receptive i) (hc : CommonInputs i) {a : ℕ}
    (ha : a < i.anchors.val.length) :
    (Transition.Adapter.product (inputOf i) (plantOf i) (transducerOf i)).WellFormed
      (legalOf i (anchorOf i a)) ((anchorOf i a).start (transducerOf i)) :=
  wellFormed_of_bisimulation (candidate_bisimulation hs) (fun _ => Iff.rfl)
    (fun p q hpq h => by rw [← candidate_mark hpq, Option.isSome_map]; exact h)
    (start_candidate hs a) (wellFormed hs hr hc ha .Candidate)
    (finiteBranching_of_bisimulation (candidate_bisimulation hs)
      (fun p => (stateOf (mems .Candidate i) p, memOf (mems .Candidate i) p))
      (fun _ q ⟨hp, hm⟩ => by rw [hp, stateOf_pid hm, memOf_pid hm])
      (start_candidate hs a) (wellFormed hs hr hc ha .Candidate).branching)

/-- An `Exact` verdict gives `AdapterExact` for the generic reading of the instance: at every
anchor in range, under every context over the H monitor of the anchor, the generic H system
and the generic product C x T have the same finite and infinite outcomes. -/
theorem adapterExact_of_validate (i : Inst) (h : adapter.validate i = ok .Exact) :
    Transition.Adapter.AdapterExact (legalOf i) (inputOf i) (canonicalOf i) (plantOf i)
      (transducerOf i) (anchorsOf i) := by
  obtain ⟨hs, hr, hl⟩ := validate_sound i h
  have hc := commonInputs_of_languagesEqual hl
  refine (Transition.Adapter.adapterExact_iff (fun x hx => ?_) (fun x hx => ?_)).mpr
    fun x hx => ?_
  · obtain ⟨a, ha, rfl⟩ := hx
    exact canonical_wellFormed hs hr hc ha
  · obtain ⟨a, ha, rfl⟩ := hx
    exact product_wellFormed hs hr hc ha
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨ho, hm⟩ := languagesEqual_iff.mp hl a ha
    have hH := canonical_bisimulation (i := i) hs
    have hC := candidate_bisimulation (i := i) hs
    refine ⟨fun w => ?_, fun w m' => ?_⟩
    · exact ((openLanguagesEqual_of_bisimilar ⟨Eq, hH, start_canonical a⟩ w).symm.trans
        (ho w)).trans (openLanguagesEqual_of_bisimilar ⟨Pid i, hC, start_candidate hs a⟩ w)
    · rw [marked_map_iff_of_bisimulation hH toMark (fun p q hpq => hpq ▸ canonical_mark p)
          (start_canonical a),
        marked_map_iff_of_bisimulation hC toMark (fun _ _ hpq => candidate_mark hpq)
          (start_candidate hs a)]
      exact exists_congr fun m => and_congr_right fun _ => hm w m

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.system

/-- info: 'Minerva.Verification.Adapter.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.legal

/-- info: 'Minerva.Verification.Adapter.CommonInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.CommonInputs

/-- info: 'Minerva.Verification.Adapter.reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.reach_iff

/-- info: 'Minerva.Verification.Adapter.open_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.open_iff

/-- info: 'Minerva.Verification.Adapter.step_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.step_of_row

/-- info: 'Minerva.Verification.Adapter.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.terminal_iff

/-- info: 'Minerva.Verification.Adapter.marked_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.marked_iff

/-- info: 'Minerva.Verification.Adapter.quiescent_iff_system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.quiescent_iff_system

/-- info: 'Minerva.Verification.Adapter.languagesEqual_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.languagesEqual_iff

/-- info: 'Minerva.Verification.Adapter.commonInputs_of_languagesEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.commonInputs_of_languagesEqual

/-- info: 'Minerva.Verification.Adapter.quiescent_of_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.quiescent_of_input

/-- info: 'Minerva.Verification.Adapter.silent_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silent_acc

/-- info: 'Minerva.Verification.Adapter.finite_branching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.finite_branching

/-- info: 'Minerva.Verification.Adapter.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.wellFormed

/-- info: 'Minerva.Verification.Adapter.validate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_exact

/-- info: 'Minerva.Verification.Adapter.not_languagesEqual_of_distinguishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.not_languagesEqual_of_distinguishes

/-- info: 'Minerva.Verification.Adapter.validate_nonexact_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_nonexact_not_exact

/-- info: 'Minerva.Verification.Adapter.validate_nonexact_not_exact_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_nonexact_not_exact_canonical

/-- info: 'Minerva.Verification.Adapter.validate_nonexact_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.validate_nonexact_input

/-- info: 'Minerva.Verification.Adapter.toMark' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.toMark

/-- info: 'Minerva.Verification.Adapter.inputOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.inputOf

/-- info: 'Minerva.Verification.Adapter.canonicalOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.canonicalOf

/-- info: 'Minerva.Verification.Adapter.plantOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.plantOf

/-- info: 'Minerva.Verification.Adapter.pickOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pickOf

/-- info: 'Minerva.Verification.Adapter.transducerOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.transducerOf

/-- info: 'Minerva.Verification.Adapter.anchorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.anchorOf

/-- info: 'Minerva.Verification.Adapter.anchorsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.anchorsOf

/-- info: 'Minerva.Verification.Adapter.legalOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.legalOf

/-- info: 'Minerva.Verification.Adapter.Pid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Pid

/-- info: 'Minerva.Verification.Adapter.legalOf_anchorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.legalOf_anchorOf

/-- info: 'Minerva.Verification.Adapter.start_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.start_canonical

/-- info: 'Minerva.Verification.Adapter.getD_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.getD_lt

/-- info: 'Minerva.Verification.Adapter.pick_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pick_lt

/-- info: 'Minerva.Verification.Adapter.start_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.start_candidate

/-- info: 'Minerva.Verification.Adapter.canonical_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.canonical_step_iff

/-- info: 'Minerva.Verification.Adapter.canonical_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.canonical_bisimulation

/-- info: 'Minerva.Verification.Adapter.canonical_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.canonical_mark

/-- info: 'Minerva.Verification.Adapter.candidate_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.candidate_bisimulation

/-- info: 'Minerva.Verification.Adapter.candidate_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.candidate_mark

/-- info: 'Minerva.Verification.Adapter.canonical_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.canonical_wellFormed

/-- info: 'Minerva.Verification.Adapter.product_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.product_wellFormed

/-- info: 'Minerva.Verification.Adapter.adapterExact_of_validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.adapterExact_of_validate

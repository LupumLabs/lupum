import Minerva.Affect.DependentCode.TypedWitness

/-! Specialization: the tag witness is as complete as every typed model.

If a typed model moves a point, then generic evaluation with the tags of the concrete run
finishes and moves. A label map sends the labels of the generic run to concrete values. It
need not be injective. Every recorded row commutes with the bijection of its key under the
map, so a hit gives the concrete answer. With soundness, a finished moving transcript exists
exactly when some typed model moves some point. The frame and limit laws make finished
transcripts prefix-free, so the transcript enumeration lists every finished transcript.
-/

namespace Minerva.Affect.DependentCode.TypedWitness

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Generic

/-! ## Label maps -/

/-- A partial map from generic labels to concrete leaves. Labels are global, so the width is
part of the image. -/
abbrev LabelMap (M : Model) : Type := Nat → Option (Σ n, M.carrier n)

/-- `Lift M φ X v c`: under `φ`, the generic value `v` stands for the concrete value `c`. -/
inductive Lift (M : Model) (φ : LabelMap M) : (X : Code) → GVal → Val M.carrier X → Prop where
  | leaf {n l : Nat} {c : M.carrier n} : φ l = some ⟨n, c⟩ → Lift M φ (.fin n) (.leaf n l) c
  | pair {a b : Code} {u v : GVal} {c₁ : Val M.carrier a} {c₂ : Val M.carrier b} :
      Lift M φ a u c₁ → Lift M φ b v c₂ →
      Lift M φ (.product a b) (.pair u v) ((c₁, c₂) : Val M.carrier (.product a b))
  | inl {a b : Code} {u : GVal} {c : Val M.carrier a} :
      Lift M φ a u c → Lift M φ (.sum a b) (.inl u) (Sum.inl c : Val M.carrier (.sum a b))
  | inr {a b : Code} {v : GVal} {c : Val M.carrier b} :
      Lift M φ b v c → Lift M φ (.sum a b) (.inr v) (Sum.inr c : Val M.carrier (.sum a b))

/-- `φ'` keeps every assignment of `φ`. -/
def Extends {M : Model} (φ φ' : LabelMap M) : Prop :=
  ∀ l a, φ l = some a → φ' l = some a

/-- No label from `next` on is assigned. -/
def Unassigned {M : Model} (φ : LabelMap M) (next : Nat) : Prop :=
  ∀ l, next ≤ l → φ l = none

/-- Every row commutes with the bijection of its key under `φ`. -/
def Agree (M : Model) (φ : LabelMap M) (rows : List Row) : Prop :=
  ∀ r ∈ rows, ∃ a b, Lift M φ r.key.src r.src a ∧ Lift M φ r.key.tgt r.tgt b ∧ M.atom r.key a = b

theorem Extends.refl {M : Model} (φ : LabelMap M) : Extends φ φ := fun _ _ h => h

theorem Extends.trans {M : Model} {φ φ' φ'' : LabelMap M} (h : Extends φ φ')
    (h' : Extends φ' φ'') : Extends φ φ'' := fun l a e => h' l a (h l a e)

theorem Lift.mono {M : Model} {φ φ' : LabelMap M} (ext : Extends φ φ') {X : Code} {v : GVal}
    {c : Val M.carrier X} (h : Lift M φ X v c) : Lift M φ' X v c := by
  induction h with
  | leaf e => exact .leaf (ext _ _ e)
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

/-- A generic value stands for at most one concrete value. -/
theorem Lift.unique {M : Model} {φ : LabelMap M} {X : Code} {v : GVal} {c c' : Val M.carrier X}
    (h : Lift M φ X v c) (h' : Lift M φ X v c') : c = c' := by
  induction h with
  | leaf e =>
    cases h' with
    | leaf e' =>
      rw [e] at e'
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj e')).2
  | pair _ _ ih1 ih2 =>
    cases h' with
    | pair h1 h2 => rw [ih1 h1, ih2 h2]
  | inl _ ih =>
    cases h' with
    | inl h1 => rw [ih h1]
  | inr _ ih =>
    cases h' with
    | inr h1 => rw [ih h1]

theorem Agree.mono {M : Model} {φ φ' : LabelMap M} (ext : Extends φ φ') {rows : List Row}
    (h : Agree M φ rows) : Agree M φ' rows := fun r hr => by
  obtain ⟨a, b, ha, hb, e⟩ := h r hr
  exact ⟨a, b, ha.mono ext, hb.mono ext, e⟩

/-! ## The tag reader -/

/-- The tags of a concrete value, in the order that `fresh` reads them: left first. -/
def readTags (C : Nat → Type) : (X : Code) → Val C X → List Bool
  | .fin _, _ => []
  | .product a b, c => readTags C a c.1 ++ readTags C b c.2
  | .sum a b, c => Sum.elim (fun c => false :: readTags C a c) (fun c => true :: readTags C b c) c

/-- A fresh value read with the tags of a concrete value stands for that value under an
extension of the label map at the new labels only. -/
theorem fresh_sim (M : Model) : ∀ (X : Code) (c : Val M.carrier X) (φ : LabelMap M)
    (st : Generic.State), Unassigned φ st.next →
    ∃ (v : GVal) (s : Generic.State) (φ' : LabelMap M),
      (∀ rest, fresh X { st with tags := readTags M.carrier X c ++ rest } =
        .ok (v, { s with tags := rest })) ∧
      s.rows = st.rows ∧ s.calls = st.calls ∧ st.next ≤ s.next ∧ Extends φ φ' ∧
      Unassigned φ' s.next ∧ Lift M φ' X v c
  | .fin n, c, φ, st, un => by
    refine ⟨.leaf n st.next, { st with next := st.next + 1 },
      Function.update φ st.next (some ⟨n, c⟩), fun rest => rfl, rfl, rfl, Nat.le_succ _,
      ?_, ?_, .leaf (Function.update_self ..)⟩
    · intro l a e
      have hl : l ≠ st.next := fun hl => by rw [hl, un _ (Nat.le_refl _)] at e; simp at e
      rw [Function.update_of_ne hl]
      exact e
    · intro l hl
      have hne : l ≠ st.next := by simp only at hl; omega
      rw [Function.update_of_ne hne]
      exact un l (by simp only at hl; omega)
  | .product a b, c, φ, st, un => by
    obtain ⟨u, s1, φ1, e1, r1, c1, n1, x1, un1, l1⟩ := fresh_sim M a c.1 φ st un
    obtain ⟨v, s2, φ2, e2, r2, c2, n2, x2, un2, l2⟩ := fresh_sim M b c.2 φ1 s1 un1
    refine ⟨.pair u v, s2, φ2, fun rest => ?_, r2.trans r1, c2.trans c1, Nat.le_trans n1 n2,
      x1.trans x2, un2, .pair (l1.mono x2) l2⟩
    simp only [readTags, List.append_assoc, fresh, e1, e2]
  | .sum a b, c, φ, st, un => by
    rcases c with c | c
    · obtain ⟨u, s1, φ1, e1, r1, c1, n1, x1, un1, l1⟩ := fresh_sim M a c φ st un
      exact ⟨.inl u, s1, φ1, fun rest => by simp only [readTags, Sum.elim_inl, List.cons_append,
        fresh, e1], r1, c1, n1, x1, un1, .inl l1⟩
    · obtain ⟨u, s1, φ1, e1, r1, c1, n1, x1, un1, l1⟩ := fresh_sim M b c φ st un
      exact ⟨.inr u, s1, φ1, fun rest => by simp only [readTags, Sum.elim_inr, List.cons_append,
        fresh, e1], r1, c1, n1, x1, un1, .inr l1⟩

/-! ## Simulation -/

/-- The simulation claim for one word and one direction: from a lifted input, some tags make
the generic evaluation finish with a lift of the concrete output. -/
abbrev Simulates (M : Model) (limit : Nat) {x y : Code} (w : Map x y) (d : Bool) (X Y : Code)
    (f : Val M.carrier X → Val M.carrier Y) : Prop :=
  ∀ (p : GVal) (c : Val M.carrier X) (φ : LabelMap M) (st : Generic.State),
    Unassigned φ st.next → Agree M φ st.rows → Lift M φ X p c → st.calls + w.visits ≤ limit →
    ∃ (t : List Bool) (q : GVal) (s : Generic.State) (φ' : LabelMap M),
      (∀ rest, ev limit w d p { st with tags := t ++ rest } =
        .ok (q, { s with tags := rest })) ∧
      Extends φ φ' ∧ Unassigned φ' s.next ∧ Agree M φ' s.rows ∧ Lift M φ' Y q (f c) ∧
      s.calls ≤ st.calls + w.visits

/-- One atom call simulates the bijection of its key, forward and backward. -/
theorem call_sim (M : Model) (limit : Nat) (k : AtomKey) :
    Simulates M limit (.atom k) true k.src k.tgt (M.atom k) ∧
      Simulates M limit (.atom k) false k.tgt k.src (M.atom k).symm := by
  constructor
  · intro p c φ st un ag hp hl
    simp only [Map.visits] at hl
    cases hlook : lookup k true p st.rows with
    | some q =>
      obtain ⟨⟨k', a, b⟩, hr, hk, hin, hout⟩ := lookup_some hlook
      simp only [Row.input, Row.output] at hk hin hout
      subst hk; subst hin; subst hout
      obtain ⟨a', b', ha, hb, e⟩ := ag _ hr
      have := ha.unique hp
      subst this; subst e
      refine ⟨[], b, { st with calls := st.calls + 1 }, φ, fun rest => ?_, Extends.refl _, un,
        ag, hb, by simp only [Map.visits]; omega⟩
      simp only [ev, call, List.nil_append, hlook, if_neg (show ¬ limit ≤ st.calls by omega)]
    | none =>
      obtain ⟨q, s, φ', e, r, cs, n, x, un', lq⟩ := fresh_sim M k.tgt (M.atom k c) φ st un
      refine ⟨readTags M.carrier k.tgt (M.atom k c), q,
        { s with rows := Row.make k true p q :: s.rows, calls := s.calls + 1 }, φ',
        fun rest => ?_, x, un', ?_, lq, by simp only [Map.visits, cs]; omega⟩
      · simp only [ev, call, hlook, if_neg (show ¬ limit ≤ st.calls by omega)]
        simp only [side, e]
      · intro row hrow
        rcases List.mem_cons.mp hrow with h | h
        · subst h
          exact ⟨c, M.atom k c, hp.mono x, lq, rfl⟩
        · rw [r] at h
          exact (ag.mono x) row h
  · intro p c φ st un ag hp hl
    simp only [Map.visits] at hl
    cases hlook : lookup k false p st.rows with
    | some q =>
      obtain ⟨⟨k', a, b⟩, hr, hk, hin, hout⟩ := lookup_some hlook
      simp only [Row.input, Row.output] at hk hin hout
      subst hk; subst hin; subst hout
      obtain ⟨a', b', ha, hb, e⟩ := ag _ hr
      have := hb.unique hp
      subst this
      refine ⟨[], a, { st with calls := st.calls + 1 }, φ, fun rest => ?_, Extends.refl _, un,
        ag, ?_, by simp only [Map.visits]; omega⟩
      · simp only [ev, call, List.nil_append, hlook, if_neg (show ¬ limit ≤ st.calls by omega)]
      · rw [← e, Equiv.symm_apply_apply]
        exact ha
    | none =>
      obtain ⟨q, s, φ', e, r, cs, n, x, un', lq⟩ :=
        fresh_sim M k.src ((M.atom k).symm c) φ st un
      refine ⟨readTags M.carrier k.src ((M.atom k).symm c), q,
        { s with rows := Row.make k false p q :: s.rows, calls := s.calls + 1 }, φ',
        fun rest => ?_, x, un', ?_, lq, by simp only [Map.visits, cs]; omega⟩
      · simp only [ev, call, hlook, if_neg (show ¬ limit ≤ st.calls by omega)]
        simp only [side, e]
      · intro row hrow
        rcases List.mem_cons.mp hrow with h | h
        · subst h
          exact ⟨(M.atom k).symm c, c, lq, hp.mono x, Equiv.apply_symm_apply _ _⟩
        · rw [r] at h
          exact (ag.mono x) row h

/-- Generic evaluation simulates every typed model, in both directions. -/
theorem ev_sim (M : Model) (limit : Nat) : ∀ {x y : Code} (w : Map x y),
    Simulates M limit w true x y (M.eval w) ∧ Simulates M limit w false y x (M.eval w).symm := by
  intro x y w
  induction w with
  | id x =>
    constructor <;>
    · intro p c φ st un ag hp hl
      exact ⟨[], p, st, φ, fun rest => rfl, Extends.refl _, un, ag, hp, Nat.le_add_right _ _⟩
  | atom k => exact call_sim M limit k
  | inv e ih =>
    constructor
    · intro p c φ st un ag hp hl
      obtain ⟨t, q, s, φ', h, rest⟩ :=
        ih.2 p c φ st un ag hp (by simp only [Map.visits] at hl; omega)
      exact ⟨t, q, s, φ', h, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        by have := rest.2.2.2.2; simp only [Map.visits]; omega⟩
    · intro p c φ st un ag hp hl
      obtain ⟨t, q, s, φ', h, rest⟩ :=
        ih.1 p c φ st un ag hp (by simp only [Map.visits] at hl; omega)
      exact ⟨t, q, s, φ', h, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
        by have := rest.2.2.2.2; simp only [Map.visits]; omega⟩
  | comp e g ihe ihg =>
    constructor
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      obtain ⟨t1, m, s1, φ1, h1, x1, un1, ag1, l1, c1⟩ := ihe.1 p c φ st un ag hp (by omega)
      obtain ⟨t2, q, s2, φ2, h2, x2, un2, ag2, l2, c2⟩ :=
        ihg.1 m (M.eval e c) φ1 s1 un1 ag1 l1 (by omega)
      refine ⟨t1 ++ t2, q, s2, φ2, fun rest => ?_, x1.trans x2, un2, ag2, l2,
        by simp only [Map.visits]; omega⟩
      simp only [ev, List.append_assoc, h1, h2]
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      obtain ⟨t1, m, s1, φ1, h1, x1, un1, ag1, l1, c1⟩ := ihg.2 p c φ st un ag hp (by omega)
      obtain ⟨t2, q, s2, φ2, h2, x2, un2, ag2, l2, c2⟩ :=
        ihe.2 m ((M.eval g).symm c) φ1 s1 un1 ag1 l1 (by omega)
      refine ⟨t1 ++ t2, q, s2, φ2, fun rest => ?_, x1.trans x2, un2, ag2, l2,
        by simp only [Map.visits]; omega⟩
      simp only [ev, List.append_assoc, h1, h2]
  | pair a b iha ihb =>
    constructor
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      cases hp with
      | @pair _ _ u v c₁ c₂ hu hv =>
        obtain ⟨t1, q1, s1, φ1, h1, x1, un1, ag1, l1, k1⟩ := iha.1 u c₁ φ st un ag hu (by omega)
        obtain ⟨t2, q2, s2, φ2, h2, x2, un2, ag2, l2, k2⟩ :=
          ihb.1 v c₂ φ1 s1 un1 ag1 (hv.mono x1) (by omega)
        refine ⟨t1 ++ t2, .pair q1 q2, s2, φ2, fun rest => ?_, x1.trans x2, un2, ag2,
          .pair (l1.mono x2) l2, by simp only [Map.visits]; omega⟩
        simp only [ev, List.append_assoc, h1, h2]
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      cases hp with
      | @pair _ _ u v c₁ c₂ hu hv =>
        obtain ⟨t1, q1, s1, φ1, h1, x1, un1, ag1, l1, k1⟩ := iha.2 u c₁ φ st un ag hu (by omega)
        obtain ⟨t2, q2, s2, φ2, h2, x2, un2, ag2, l2, k2⟩ :=
          ihb.2 v c₂ φ1 s1 un1 ag1 (hv.mono x1) (by omega)
        refine ⟨t1 ++ t2, .pair q1 q2, s2, φ2, fun rest => ?_, x1.trans x2, un2, ag2,
          .pair (l1.mono x2) l2, by simp only [Map.visits]; omega⟩
        simp only [ev, List.append_assoc, h1, h2]
  | either a b iha ihb =>
    constructor
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      cases hp with
      | @inl _ _ u c₁ hu =>
        have := le_max_left a.visits b.visits
        obtain ⟨t, q, s, φ', h, x, un', ag', l, k⟩ := iha.1 u c₁ φ st un ag hu (by omega)
        exact ⟨t, .inl q, s, φ', fun rest => by simp only [ev, h], x, un', ag', .inl l,
          by simp only [Map.visits]; omega⟩
      | @inr _ _ v c₂ hv =>
        have := le_max_right a.visits b.visits
        obtain ⟨t, q, s, φ', h, x, un', ag', l, k⟩ := ihb.1 v c₂ φ st un ag hv (by omega)
        exact ⟨t, .inr q, s, φ', fun rest => by simp only [ev, h], x, un', ag', .inr l,
          by simp only [Map.visits]; omega⟩
    · intro p c φ st un ag hp hl
      simp only [Map.visits] at hl
      cases hp with
      | @inl _ _ u c₁ hu =>
        have := le_max_left a.visits b.visits
        obtain ⟨t, q, s, φ', h, x, un', ag', l, k⟩ := iha.2 u c₁ φ st un ag hu (by omega)
        exact ⟨t, .inl q, s, φ', fun rest => by simp only [ev, h], x, un', ag', .inl l,
          by simp only [Map.visits]; omega⟩
      | @inr _ _ v c₂ hv =>
        have := le_max_right a.visits b.visits
        obtain ⟨t, q, s, φ', h, x, un', ag', l, k⟩ := ihb.2 v c₂ φ st un ag hv (by omega)
        exact ⟨t, .inr q, s, φ', fun rest => by simp only [ev, h], x, un', ag', .inr l,
          by simp only [Map.visits]; omega⟩

/-- Specialization. If a typed model moves a point, a transcript makes the generic run
finish and move, with at most `T(w)` calls. -/
theorem moves_of_model_moves (M : Model) {x : Code} (w : Map x x) (c : Val M.carrier x)
    (moved : M.eval w c ≠ c) :
    ∃ tags o, Generic.run w tags w.visits = .ok o ∧ o.start ≠ o.finish := by
  obtain ⟨v, s0, φ1, e0, r0, c0, -, x1, un1, l1⟩ :=
    fresh_sim M x c (fun _ => none) (State.init []) (fun _ _ => rfl)
  obtain ⟨t, q, s1, φ2, e1, x2, -, -, l2, -⟩ := (ev_sim M w.visits w).1 v c φ1 s0 un1
    (by intro r hr; simp [r0, State.init] at hr) l1 (by simp [c0, State.init])
  refine ⟨readTags M.carrier x c ++ t, ⟨v, q, { s1 with tags := [] }⟩, ?_, ?_⟩
  · have h0 := e0 t
    have h1 := e1 []
    simp only [List.append_nil] at h1
    unfold Generic.run
    simp only [State.init] at h0 ⊢
    rw [h0]
    simp only [h1]
  · intro same
    apply moved
    have hs : v = q := same
    subst hs
    exact ((l1.mono x2).unique l2).symm

/-- The tag witness is complete relative to typed models, with the transcript bound. -/
theorem tagWitness_complete_of_model {x : Code} (w : Map x x)
    (h : ∃ (M : Model) (c : Val M.carrier x), M.eval w c ≠ c) :
    ∃ tags o, Generic.run w tags w.visits = .ok o ∧ o.start ≠ o.finish ∧
      tags.length ≤ sums x + w.visits * tagBound w := by
  obtain ⟨M, c, moved⟩ := h
  obtain ⟨tags, o, hrun, hmove⟩ := moves_of_model_moves M w c moved
  exact ⟨tags, o, hrun, hmove, tags_length_le hrun⟩

/-- Some typed model moves some point exactly when some transcript finishes and moves. -/
theorem model_moves_iff_tagWitness {x : Code} (w : Map x x) :
    (∃ (M : Model) (c : Val M.carrier x), M.eval w c ≠ c) ↔
      ∃ tags limit o, Generic.run w tags limit = .ok o ∧ o.start ≠ o.finish := by
  constructor
  · intro h
    obtain ⟨tags, o, hrun, hmove, -⟩ := tagWitness_complete_of_model w h
    exact ⟨tags, w.visits, o, hrun, hmove⟩
  · rintro ⟨tags, limit, o, hrun, hmove⟩
    obtain ⟨-, fs, ff, -⟩ := run_spec hrun
    refine ⟨Model.ofRun hrun, toVal x o.start, ?_⟩
    rw [Model.ofRun_eval hrun]
    exact fun e => hmove (toVal_inj fs ff e.symm)


/-! ## The intended interpretation is a typed model -/

/-- Values over `Fin` carriers are the intended values. -/
def valEl : (X : Code) → Val Fin X ≃ El X
  | .fin _ => Equiv.refl _
  | .sum a b => Equiv.sumCongr (valEl a) (valEl b)
  | .product a b => Equiv.prodCongr (valEl a) (valEl b)

/-- The intended model: `Fin` carriers and the intended bijection of each key. -/
abbrev Model.intended : Model :=
  ⟨Fin, fun k => (valEl k.src).trans (k.denote.trans (valEl k.tgt).symm)⟩

/-- The intended model evaluates every word as its intended interpretation. -/
theorem intended_eval {x y : Code} (w : Map x y) :
    Model.intended.eval w = (valEl x).trans (w.denote.trans (valEl y).symm) := by
  induction w with
  | id => exact Equiv.ext fun c => by simp [Model.eval, Map.denote]
  | atom => rfl
  | inv e ih =>
    refine Equiv.ext fun c => ?_
    simp only [Model.eval, Map.denote, ih]
    rfl
  | comp e h ihe ihh =>
    refine Equiv.ext fun c => ?_
    simp [Model.eval, Map.denote, ihe, ihh, Equiv.trans_apply]
  | pair a b iha ihb =>
    refine Equiv.ext fun c => ?_
    obtain ⟨c₁, c₂⟩ := c
    simp only [Model.eval, iha, ihb]
    rfl
  | either a b iha ihb =>
    refine Equiv.ext fun c => ?_
    rcases c with c | c
    · simp only [Model.eval, iha]
      rfl
    · simp only [Model.eval, ihb]
      rfl

/-- A word whose intended interpretation moves a point has a finished moving transcript. -/
theorem tagWitness_of_denote_moves {x : Code} (w : Map x x) (c : El x)
    (moved : w.denote c ≠ c) :
    ∃ tags o, Generic.run w tags w.visits = .ok o ∧ o.start ≠ o.finish := by
  refine moves_of_model_moves Model.intended w ((valEl x).symm c) ?_
  rw [intended_eval]
  intro e
  apply moved
  have := congrArg (valEl x) e
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using this

/-! ## Frame and limit laws -/

/-- Unread tags do not change a fresh value. -/
theorem fresh_frame (extra : List Bool) : ∀ {X : Code} {st st' : Generic.State} {v : GVal},
    fresh X st = .ok (v, st') →
    fresh X { st with tags := st.tags ++ extra } = .ok (v, { st' with tags := st'.tags ++ extra })
  | .fin n, st, st', v, h => by
    simp only [fresh, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .product a b, st, st', v, h => by
    simp only [fresh] at h
    split at h
    · simp at h
    · rename_i u s1 h1
      split at h
      · simp at h
      · rename_i u' s2 h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [fresh, fresh_frame extra h1, fresh_frame extra h2]
  | .sum a b, st, st', v, h => by
    simp only [fresh] at h
    split at h
    · simp at h
    · rename_i rest htags
      split at h
      · simp at h
      · rename_i u s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e := fresh_frame extra h1
        simp only at e
        simp only [fresh, htags, List.cons_append, e]
    · rename_i rest htags
      split at h
      · simp at h
      · rename_i u s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e := fresh_frame extra h1
        simp only at e
        simp only [fresh, htags, List.cons_append, e]

theorem call_frame {limit limit' : Nat} (hl : limit ≤ limit') (extra : List Bool)
    {k : AtomKey} {d : Bool} {p q : GVal} {st st' : Generic.State}
    (h : call limit k d p st = .ok (q, st')) :
    call limit' k d p { st with tags := st.tags ++ extra } =
      .ok (q, { st' with tags := st'.tags ++ extra }) := by
  unfold call at h
  split at h
  · simp at h
  rename_i hnot
  have hc : ¬ limit' ≤ st.calls := by omega
  split at h
  · rename_i q' hit
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [call, hc, if_false, hit]
  · rename_i miss
    split at h
    · simp at h
    · rename_i q' s1 hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [call, hc, if_false, miss, fresh_frame extra hfr]

/-- Unread tags and a larger call limit do not change a finished evaluation. -/
theorem ev_frame {limit limit' : Nat} (hl : limit ≤ limit') (extra : List Bool) :
    ∀ {x y : Code} (w : Map x y) {d : Bool} {p q : GVal} {st st' : Generic.State},
    ev limit w d p st = .ok (q, st') →
    ev limit' w d p { st with tags := st.tags ++ extra } =
      .ok (q, { st' with tags := st'.tags ++ extra }) := by
  intro x y w
  induction w with
  | id =>
    intro d p q st st' h
    simp only [ev, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | atom k => intro d p q st st' h; exact call_frame hl extra h
  | inv e ih => intro d p q st st' h; exact ih h
  | comp e g ihe ihg =>
    intro d p q st st' h
    cases d
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        simp only [ev, ihg h1, ihe h]
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        simp only [ev, ihe h1, ihg h]
  | pair a b iha ihb =>
    intro d p q st st' h
    cases p <;> simp only [ev] at h
    · simp at h
    · split at h
      · simp at h
      · rename_i u' s1 h1
        split at h
        · simp at h
        · rename_i v' s2 h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [ev, iha h1, ihb h2]
    · simp at h
    · simp at h
  | either a b iha ihb =>
    intro d p q st st' h
    cases p <;> simp only [ev] at h
    · simp at h
    · simp at h
    · split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ev, iha h1]
    · split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ev, ihb h1]

theorem call_frame_error {limit : Nat} (extra : List Bool) {k : AtomKey} {d : Bool} {p : GVal}
    {st : Generic.State} {r : Refusal} (h : call limit k d p st = .error r)
    (hr : r ≠ .tagsExhausted) :
    call limit k d p { st with tags := st.tags ++ extra } = .error r := by
  unfold call at h
  split at h
  · rename_i hc
    simp only [Except.error.injEq] at h
    subst h
    simp only [call, hc, if_true]
  rename_i hc
  split at h
  · simp at h
  · split at h
    · rename_i r1 h1
      simp only [Except.error.injEq] at h
      subst h
      exact absurd (fresh_error h1) hr
    · simp at h

/-- Unread tags do not change a refusal other than `tagsExhausted`. -/
theorem ev_frame_error {limit : Nat} (extra : List Bool) :
    ∀ {x y : Code} (w : Map x y) {d : Bool} {p : GVal} {st : Generic.State} {r : Refusal},
    ev limit w d p st = .error r → r ≠ .tagsExhausted →
    ev limit w d p { st with tags := st.tags ++ extra } = .error r := by
  intro x y w
  induction w with
  | id => intro d p st r h; simp [ev] at h
  | atom k => intro d p st r h hr; exact call_frame_error extra h hr
  | inv e ih => intro d p st r h hr; exact ih h hr
  | comp e g ihe ihg =>
    intro d p st r h hr
    cases d
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        simp only [ev, ihg h1 hr]
      · rename_i m s1 h1
        simp only [ev, ev_frame (Nat.le_refl _) extra g h1, ihe h hr]
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        simp only [ev, ihe h1 hr]
      · rename_i m s1 h1
        simp only [ev, ev_frame (Nat.le_refl _) extra e h1, ihg h hr]
  | pair a b iha ihb =>
    intro d p st r h hr
    cases p <;> simp only [ev] at h ⊢
    · exact h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        simp only [iha h1 hr]
      · rename_i u' s1 h1
        split at h
        · rename_i r2 h2
          simp only [Except.error.injEq] at h
          subst h
          simp only [ev_frame (Nat.le_refl _) extra a h1, ihb h2 hr]
        · simp at h
    · exact h
    · exact h
  | either a b iha ihb =>
    intro d p st r h hr
    cases p <;> simp only [ev] at h ⊢
    · exact h
    · exact h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        simp only [iha h1 hr]
      · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        simp only [ihb h1 hr]
      · simp at h

/-- A finished run, its fresh start and its evaluation. -/
theorem run_ok_parts {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat} {o : Outcome}
    (h : Generic.run w tags limit = .ok o) : ∃ st : Generic.State,
      fresh x (State.init tags) = .ok (o.start, st) ∧
      ev limit w true o.start st = .ok (o.finish, o.state) ∧ o.state.tags = [] := by
  unfold Generic.run at h
  split at h
  · simp at h
  · rename_i start st hfr
    split at h
    · simp at h
    · rename_i finish st2 hev
      split at h
      · rename_i htags
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨st, hfr, hev, htags⟩
      · simp at h

/-- A larger call limit keeps every finished run. -/
theorem run_mono_limit {x : Code} {w : Map x x} {tags : List Bool} {limit limit' : Nat}
    {o : Outcome} (h : Generic.run w tags limit = .ok o) (hl : limit ≤ limit') :
    Generic.run w tags limit' = .ok o := by
  obtain ⟨st, h0, h1, ht⟩ := run_ok_parts h
  have e1 := ev_frame hl [] w h1
  simp only [List.append_nil] at e1
  have e1' : ev limit' w true o.start st = .ok (o.finish, o.state) := e1
  unfold Generic.run
  simp only [h0, e1', ht]

/-- Finished transcripts are prefix-free: extra tags are refused as trailing. -/
theorem run_append_trailing {x : Code} {w : Map x x} {tags extra : List Bool} {limit : Nat}
    {o : Outcome} (h : Generic.run w tags limit = .ok o) (hs : extra ≠ []) :
    Generic.run w (tags ++ extra) limit = .error .trailingTags := by
  obtain ⟨st, h0, h1, ht⟩ := run_ok_parts h
  have e0 : fresh x (State.init (tags ++ extra)) =
      .ok (o.start, { st with tags := st.tags ++ extra }) :=
    fresh_frame extra h0
  have e1 := ev_frame (Nat.le_refl _) extra w h1
  obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hs
  unfold Generic.run
  simp only [e0, e1, ht, List.nil_append]

/-- A refusal other than `tagsExhausted` survives extra tags. -/
theorem run_frame_error {x : Code} {w : Map x x} {tags : List Bool} (extra : List Bool)
    {limit : Nat} {r : Refusal} (h : Generic.run w tags limit = .error r)
    (hr : r ≠ .tagsExhausted) : Generic.run w (tags ++ extra) limit = .error r := by
  unfold Generic.run at h ⊢
  split at h
  · rename_i r1 h1
    simp only [Except.error.injEq] at h
    subst h
    exact absurd (fresh_error h1) hr
  · rename_i start st hfr
    have e0 : fresh x (State.init (tags ++ extra)) =
        .ok (start, { st with tags := st.tags ++ extra }) := fresh_frame extra hfr
    rw [e0]
    split at h
    · rename_i r1 h1
      simp only [Except.error.injEq] at h
      subst h
      simp only [ev_frame_error extra w h1 hr]
    · rename_i finish st2 hev
      simp only [ev_frame (Nat.le_refl _) extra w hev]
      split at h
      · simp at h
      · rename_i b rest htags
        simp only [Except.error.injEq] at h
        subst h
        simp only [htags, List.cons_append]

/-- Acceptance is monotone in the call limit. -/
theorem accepts_mono {x : Code} {w : Map x x} {tags : List Bool} {limit limit' : Nat}
    (h : Generic.accepts w tags limit = true) (hl : limit ≤ limit') :
    Generic.accepts w tags limit' = true := by
  unfold Generic.accepts Generic.validate at h ⊢
  cases hr : Generic.run w tags limit with
  | error r => simp [hr] at h
  | ok o =>
    rw [run_mono_limit hr hl]
    simpa [hr] using h

/-! ## Transcript enumeration -/

/-- All complete transcripts below a prefix: extend at each exhausted tag stream. -/
def Generic.complete {x : Code} (w : Map x x) (limit : Nat) : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | fuel + 1, tags =>
    match Generic.run w tags limit with
    | .ok _ => [tags]
    | .error .tagsExhausted =>
      Generic.complete w limit fuel (tags ++ [false]) ++
        Generic.complete w limit fuel (tags ++ [true])
    | .error _ => []

/-- Every listed transcript finishes. -/
theorem complete_finishes {x : Code} (w : Map x x) (limit : Nat) :
    ∀ (fuel : Nat) (pre t : List Bool), t ∈ Generic.complete w limit fuel pre →
      ∃ o, Generic.run w t limit = .ok o := by
  intro fuel
  induction fuel with
  | zero => intro pre t h; simp [Generic.complete] at h
  | succ fuel ih =>
    intro pre t h
    unfold Generic.complete at h
    split at h
    · rename_i o hr
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨o, hr⟩
    · rcases List.mem_append.mp h with h | h
      · exact ih _ _ h
      · exact ih _ _ h
    · simp at h

/-- Every finished transcript that extends the prefix by fewer than `fuel` tags is listed. -/
theorem mem_complete {x : Code} (w : Map x x) (limit : Nat) :
    ∀ (fuel : Nat) (pre suf : List Bool) (o : Outcome),
      Generic.run w (pre ++ suf) limit = .ok o → suf.length < fuel →
      pre ++ suf ∈ Generic.complete w limit fuel pre := by
  intro fuel
  induction fuel with
  | zero => intro pre suf o _ h; simp at h
  | succ fuel ih =>
    intro pre suf o h hlen
    unfold Generic.complete
    cases hr : Generic.run w pre limit with
    | ok o' =>
      cases suf with
      | nil => simp
      | cons b s =>
        rw [run_append_trailing hr (List.cons_ne_nil b s)] at h
        simp at h
    | error r =>
      cases r with
      | tagsExhausted =>
        cases suf with
        | nil => simp [hr] at h
        | cons b s =>
          have e : pre ++ b :: s = (pre ++ [b]) ++ s := by simp
          rw [e] at h ⊢
          have := ih (pre ++ [b]) s o h (by simp at hlen; omega)
          cases b
          · exact List.mem_append_left _ this
          · exact List.mem_append_right _ this
      | _ =>
        rw [run_frame_error suf hr (by decide)] at h
        simp at h

/-- With fuel above the transcript bound, the enumeration lists exactly the finished
transcripts. -/
theorem mem_complete_iff {x : Code} (w : Map x x) (limit fuel : Nat)
    (enough : sums x + w.visits * tagBound w < fuel) (t : List Bool) :
    t ∈ Generic.complete w limit fuel [] ↔ ∃ o, Generic.run w t limit = .ok o := by
  constructor
  · exact complete_finishes w limit fuel [] t
  · rintro ⟨o, h⟩
    have := mem_complete w limit fuel [] t o (by simpa using h)
      (Nat.lt_of_le_of_lt (tags_length_le h) enough)
    simpa using this

end Minerva.Affect.DependentCode.TypedWitness

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.LabelMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.LabelMap

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Lift

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Extends' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Extends

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Unassigned' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Unassigned

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Agree' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Agree

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Extends.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Extends.refl

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Extends.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Extends.trans

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Lift.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Lift.mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Lift.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Lift.unique

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Agree.mono' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Agree.mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.readTags' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.readTags

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.fresh_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.fresh_sim

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Simulates' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Simulates

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.call_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.call_sim

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.ev_sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.ev_sim

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.moves_of_model_moves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.moves_of_model_moves

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.tagWitness_complete_of_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.tagWitness_complete_of_model

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.model_moves_iff_tagWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.model_moves_iff_tagWitness

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.valEl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.valEl

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.intended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.intended

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.intended_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.intended_eval

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.tagWitness_of_denote_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.tagWitness_of_denote_moves

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.fresh_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.fresh_frame

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.call_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.call_frame

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.ev_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.ev_frame

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.call_frame_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.call_frame_error

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.ev_frame_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.ev_frame_error

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.run_ok_parts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.run_ok_parts

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.run_mono_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.run_mono_limit

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.run_append_trailing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.run_append_trailing

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.run_frame_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.run_frame_error

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.accepts_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.accepts_mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.complete_finishes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.complete_finishes

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.mem_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.mem_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.mem_complete_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.mem_complete_iff

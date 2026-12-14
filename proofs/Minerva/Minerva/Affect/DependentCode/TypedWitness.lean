import Minerva.Affect.DependentCode.FiniteNormalizerMaps
import Mathlib.Logic.Equiv.Nat

/-! Typed models and the tag witness for structural nonidentity.

A typed model gives one carrier per `fin` width and one bijection per atom key. Every
model respects `StrEq`, so a moved point refutes `StrEq w (Map.id x)`. Generic evaluation
is a first-order function: it reads a tag transcript, draws fresh labels, and keeps one
partial table per atom key. A finished run that moves its start is a sound certificate of
structural nonidentity. This is a structural verdict only. It never asserts that the
intended interpretation moves a point.
-/

namespace Minerva.Affect.DependentCode.TypedWitness

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps

/-! ## Typed models -/

/-- Values over one carrier per `fin` width. Products and sums are literal. -/
def Val (carrier : Nat → Type) : Code → Type
  | .fin n => carrier n
  | .sum l r => Val carrier l ⊕ Val carrier r
  | .product l r => Val carrier l × Val carrier r

/-- A typed model: a carrier per width and one bijection per atom key. -/
structure Model where
  carrier : Nat → Type
  atom : (k : AtomKey) → Val carrier k.src ≃ Val carrier k.tgt

/-- Evaluation in a model. `inv` uses the inverse bijection. `either` acts on the tag. -/
def Model.eval (M : Model) : {x y : Code} → Map x y → Val M.carrier x ≃ Val M.carrier y
  | _, _, .id _ => Equiv.refl _
  | _, _, .atom k => M.atom k
  | _, _, .inv e => (M.eval e).symm
  | _, _, .comp e h => (M.eval e).trans (M.eval h)
  | _, _, .pair a b => Equiv.prodCongr (M.eval a) (M.eval b)
  | _, _, .either a b => Equiv.sumCongr (M.eval a) (M.eval b)

/-- Every model respects every `StrEq` schema in every context. -/
theorem Model.respects (M : Model) {x y : Code} {e f : Map x y} (h : StrEq e f) :
    M.eval e = M.eval f := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => simp only [Model.eval, ih]
  | comp _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | either _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | assoc => rfl
  | idl => ext; rfl
  | idr => ext; rfl
  | invr => ext; simp [Model.eval]
  | invl => ext; simp [Model.eval]
  | invinv => ext; simp [Model.eval]
  | invcomp => ext; simp [Model.eval]
  | invid => ext; simp [Model.eval]
  | invpair => exact Equiv.ext fun _ => rfl
  | inveither => exact Equiv.ext fun z => by cases z <;> rfl
  | pairid => exact Equiv.ext fun _ => rfl
  | eitherid => exact Equiv.ext fun z => by cases z <;> rfl
  | paircomp => exact Equiv.ext fun _ => rfl
  | eithercomp => exact Equiv.ext fun z => by cases z <;> rfl

/-- A point that some model moves refutes structural identity. -/
theorem moves_not_strEq (M : Model) {x : Code} (w : Map x x) (p : Val M.carrier x)
    (moved : M.eval w p ≠ p) : ¬ StrEq w (.id x) := fun h => moved (by
  rw [M.respects h]; rfl)

/-! ## Generic values -/

/-- An untyped generic value. A leaf keeps its width and a natural label. -/
inductive GVal where
  | leaf (width label : Nat)
  | pair (left right : GVal)
  | inl (value : GVal)
  | inr (value : GVal)
  deriving DecidableEq, Repr

/-- `Fits X v`: the value `v` has the code `X`. -/
inductive Fits : Code → GVal → Prop where
  | leaf (n l : Nat) : Fits (.fin n) (.leaf n l)
  | pair {a b : Code} {u v : GVal} : Fits a u → Fits b v → Fits (.product a b) (.pair u v)
  | inl {a b : Code} {u : GVal} : Fits a u → Fits (.sum a b) (.inl u)
  | inr {a b : Code} {v : GVal} : Fits b v → Fits (.sum a b) (.inr v)

/-- Every label of the value is below `bound`. -/
def Below (bound : Nat) : GVal → Prop
  | .leaf _ l => l < bound
  | .pair u v => Below bound u ∧ Below bound v
  | .inl u => Below bound u
  | .inr u => Below bound u

/-- Every label of the value is at least `bound`. -/
def AtLeast (bound : Nat) : GVal → Prop
  | .leaf _ l => bound ≤ l
  | .pair u v => AtLeast bound u ∧ AtLeast bound v
  | .inl u => AtLeast bound u
  | .inr u => AtLeast bound u

theorem Below.mono {b b' : Nat} (le : b ≤ b') : ∀ {v : GVal}, Below b v → Below b' v
  | .leaf _ _, h => Nat.lt_of_lt_of_le h le
  | .pair _ _, h => ⟨Below.mono le h.1, Below.mono le h.2⟩
  | .inl u, h => Below.mono le (v := u) h
  | .inr u, h => Below.mono le (v := u) h

theorem AtLeast.mono {b b' : Nat} (le : b' ≤ b) : ∀ {v : GVal}, AtLeast b v → AtLeast b' v
  | .leaf _ _, h => Nat.le_trans le h
  | .pair _ _, h => ⟨AtLeast.mono le h.1, AtLeast.mono le h.2⟩
  | .inl u, h => AtLeast.mono le (v := u) h
  | .inr u, h => AtLeast.mono le (v := u) h

/-- Every value has a leaf, so no value is both below and at least one bound. -/
theorem not_below_and_atLeast (b : Nat) : ∀ v : GVal, Below b v → AtLeast b v → False
  | .leaf _ _, h, h' => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h' h)
  | .pair u _, h, h' => not_below_and_atLeast b u h.1 h'.1
  | .inl u, h, h' => not_below_and_atLeast b u h h'
  | .inr u, h, h' => not_below_and_atLeast b u h h'

/-- A fresh value differs from every value of the past. -/
theorem ne_of_below_atLeast {b : Nat} {u v : GVal} (hu : Below b u) (hv : AtLeast b v) :
    u ≠ v := by
  rintro rfl
  exact not_below_and_atLeast b u hu hv

/-! ## Generic evaluation -/

/-- One table row of an atom key: a source value and a target value. -/
structure Row where
  key : AtomKey
  src : GVal
  tgt : GVal
  deriving DecidableEq, Repr

/-- The queried side of a row: the source forward, the target backward. -/
def Row.input : Bool → Row → GVal
  | true, r => r.src
  | false, r => r.tgt

/-- The answered side of a row. -/
def Row.output : Bool → Row → GVal
  | true, r => r.tgt
  | false, r => r.src

/-- The row that records the answer `q` to the query `p` in direction `d`. -/
def Row.make (k : AtomKey) : Bool → GVal → GVal → Row
  | true, p, q => ⟨k, p, q⟩
  | false, p, q => ⟨k, q, p⟩

/-- A recorded row keeps its key. -/
@[simp] theorem Row.make_key (k : AtomKey) (d : Bool) (p q : GVal) :
    (Row.make k d p q).key = k := by
  cases d <;> rfl

/-- A code by direction: `side true x y = x`, `side false x y = y`. -/
def side : Bool → Code → Code → Code
  | true, x, _ => x
  | false, _, y => y

/-- The number of sum nodes of a code. -/
def sums : Code → Nat
  | .fin _ => 0
  | .sum a b => 1 + sums a + sums b
  | .product a b => sums a + sums b

namespace Generic

/-- A refusal of generic evaluation or of the witness check. -/
inductive Refusal where
  | tagsExhausted
  | trailingTags
  | malformed
  | limit
  | fixed
  deriving DecidableEq, Repr

/-- The state: the next fresh label, the unread tags, all table rows, the atom calls. -/
structure State where
  next : Nat
  tags : List Bool
  rows : List Row
  calls : Nat
  deriving DecidableEq, Repr

/-- The start state of a transcript. -/
def State.init (tags : List Bool) : State := ⟨0, tags, [], 0⟩

/-- The first recorded answer of key `k` to the query `p` in direction `d`. -/
def lookup (k : AtomKey) (d : Bool) (p : GVal) : List Row → Option GVal
  | [] => none
  | r :: rs => if r.key = k ∧ r.input d = p then some (r.output d) else lookup k d p rs

/-- A fresh value of a code. A leaf takes the next label; a product is left first; a sum
reads one tag (`false` is left). -/
def fresh : Code → State → Except Refusal (GVal × State)
  | .fin n, st => .ok (.leaf n st.next, { st with next := st.next + 1 })
  | .product a b, st =>
    match fresh a st with
    | .error r => .error r
    | .ok (u, st) =>
      match fresh b st with
      | .error r => .error r
      | .ok (v, st) => .ok (.pair u v, st)
  | .sum a b, st =>
    match st.tags with
    | [] => .error .tagsExhausted
    | false :: rest =>
      match fresh a { st with tags := rest } with
      | .error r => .error r
      | .ok (u, st) => .ok (.inl u, st)
    | true :: rest =>
      match fresh b { st with tags := rest } with
      | .error r => .error r
      | .ok (v, st) => .ok (.inr v, st)

/-- One atom call: a hit uses the recorded answer; a miss records a fresh answer. -/
def call (limit : Nat) (k : AtomKey) (d : Bool) (p : GVal) (st : State) :
    Except Refusal (GVal × State) :=
  if limit ≤ st.calls then .error .limit else
  match lookup k d p st.rows with
  | some q => .ok (q, { st with calls := st.calls + 1 })
  | none =>
    match fresh (side d k.tgt k.src) st with
    | .error r => .error r
    | .ok (q, st') => .ok (q, { st' with rows := Row.make k d p q :: st'.rows,
                                         calls := st'.calls + 1 })

/-- Generic evaluation of a word in direction `d` (`true` is forward). Structural on the
word; `inv` flips the direction. -/
def ev (limit : Nat) : {x y : Code} → Map x y → Bool → GVal → State →
    Except Refusal (GVal × State)
  | _, _, .id _, _, p, st => .ok (p, st)
  | _, _, .atom k, d, p, st => call limit k d p st
  | _, _, .inv e, d, p, st => ev limit e (!d) p st
  | _, _, .comp e h, true, p, st =>
    match ev limit e true p st with
    | .error r => .error r
    | .ok (m, st) => ev limit h true m st
  | _, _, .comp e h, false, p, st =>
    match ev limit h false p st with
    | .error r => .error r
    | .ok (m, st) => ev limit e false m st
  | _, _, .pair a b, d, .pair u v, st =>
    match ev limit a d u st with
    | .error r => .error r
    | .ok (u', st) =>
      match ev limit b d v st with
      | .error r => .error r
      | .ok (v', st) => .ok (.pair u' v', st)
  | _, _, .pair _ _, _, .leaf _ _, _ => .error .malformed
  | _, _, .pair _ _, _, .inl _, _ => .error .malformed
  | _, _, .pair _ _, _, .inr _, _ => .error .malformed
  | _, _, .either a _, d, .inl u, st =>
    match ev limit a d u st with
    | .error r => .error r
    | .ok (u', st) => .ok (.inl u', st)
  | _, _, .either _ b, d, .inr v, st =>
    match ev limit b d v st with
    | .error r => .error r
    | .ok (v', st) => .ok (.inr v', st)
  | _, _, .either _ _, _, .leaf _ _, _ => .error .malformed
  | _, _, .either _ _, _, .pair _ _, _ => .error .malformed

/-- A finished run: the fresh start, the end value and the final state. -/
structure Outcome where
  start : GVal
  finish : GVal
  state : State
  deriving DecidableEq, Repr

/-- The run of an endomap on a transcript, with at most `limit` atom calls. The start is
fresh. The run must read every tag. -/
def run {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat) : Except Refusal Outcome :=
  match fresh x (State.init tags) with
  | .error r => .error r
  | .ok (start, st) =>
    match ev limit w true start st with
    | .error r => .error r
    | .ok (finish, st) =>
      match st.tags with
      | [] => .ok ⟨start, finish, st⟩
      | _ :: _ => .error .trailingTags

/-- The witness check: a finished run that moves its start. -/
def validate {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat) :
    Except Refusal Outcome :=
  match run w tags limit with
  | .error r => .error r
  | .ok o => if o.start = o.finish then .error .fixed else .ok o

/-! ## Invariants -/

/-- Every row has the endpoint codes of its key. -/
def RowsFit (rows : List Row) : Prop :=
  ∀ r ∈ rows, Fits r.key.src r.src ∧ Fits r.key.tgt r.tgt

/-- Every label of every row is below `bound`. -/
def RowsBelow (bound : Nat) (rows : List Row) : Prop :=
  ∀ r ∈ rows, Below bound r.src ∧ Below bound r.tgt

/-- Per key, the rows are a partial injection in both directions. -/
def RowsInjective (rows : List Row) : Prop :=
  ∀ r ∈ rows, ∀ s ∈ rows, r.key = s.key → (r.src = s.src ↔ r.tgt = s.tgt)

/-- The invariant of a reachable state. -/
structure Good (st : State) : Prop where
  fit : RowsFit st.rows
  below : RowsBelow st.next st.rows
  inj : RowsInjective st.rows

theorem lookup_some {k : AtomKey} {d : Bool} {p q : GVal} :
    ∀ {rows : List Row}, lookup k d p rows = some q →
      ∃ r ∈ rows, r.key = k ∧ r.input d = p ∧ r.output d = q
  | [], h => by simp [lookup] at h
  | r :: rs, h => by
    unfold lookup at h
    split at h
    · exact ⟨r, List.mem_cons_self .., (by assumption : r.key = k ∧ _).1,
        (by assumption : r.key = k ∧ _).2, Option.some.inj h⟩
    · obtain ⟨s, hs, rest⟩ := lookup_some h
      exact ⟨s, List.mem_cons_of_mem _ hs, rest⟩

theorem lookup_none {k : AtomKey} {d : Bool} {p : GVal} :
    ∀ {rows : List Row}, lookup k d p rows = none →
      ∀ r ∈ rows, r.key = k → r.input d ≠ p
  | [], _ => by simp
  | r :: rs, h => by
    unfold lookup at h
    split at h
    · simp at h
    · intro s hs hk
      rcases List.mem_cons.mp hs with rfl | hs
      · intro hp; exact (by assumption : ¬ (s.key = k ∧ s.input d = p)) ⟨hk, hp⟩
      · exact lookup_none h s hs hk

/-- Fresh values fit, carry only new labels, and read at most `sums X` tags. -/
theorem fresh_spec : ∀ {X : Code} {st st' : State} {v : GVal}, fresh X st = .ok (v, st') →
    Fits X v ∧ AtLeast st.next v ∧ Below st'.next v ∧ st.next ≤ st'.next ∧
      st'.rows = st.rows ∧ st'.calls = st.calls ∧
      st.tags.length ≤ st'.tags.length + sums X
  | .fin n, st, st', v, h => by
    simp only [fresh, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.leaf _ _, Nat.le_refl _, Nat.lt_succ_self _, Nat.le_succ _, rfl, rfl,
      by simp [sums]⟩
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
        obtain ⟨f1, a1, b1, n1, r1, c1, t1⟩ := fresh_spec h1
        obtain ⟨f2, a2, b2, n2, r2, c2, t2⟩ := fresh_spec h2
        refine ⟨.pair f1 f2, ⟨a1, AtLeast.mono n1 a2⟩, ⟨Below.mono n2 b1, b2⟩,
          Nat.le_trans n1 n2, r2.trans r1, c2.trans c1, ?_⟩
        simp only [sums]; omega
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
        obtain ⟨f1, a1, b1, n1, r1, c1, t1⟩ := fresh_spec h1
        refine ⟨.inl f1, a1, b1, n1, r1, c1, ?_⟩
        simp only [htags, List.length_cons, sums] at t1 ⊢; omega
    · rename_i rest htags
      split at h
      · simp at h
      · rename_i u s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨f1, a1, b1, n1, r1, c1, t1⟩ := fresh_spec h1
        refine ⟨.inr f1, a1, b1, n1, r1, c1, ?_⟩
        simp only [htags, List.length_cons, sums] at t1 ⊢; omega

/-- A fresh value never fails for a reason other than exhausted tags. -/
theorem fresh_error : ∀ {X : Code} {st : State} {r : Refusal}, fresh X st = .error r →
    r = .tagsExhausted
  | .fin _, _, _, h => by simp [fresh] at h
  | .product a b, st, r, h => by
    simp only [fresh] at h
    split at h
    · rename_i r1 h1
      simp only [Except.error.injEq] at h
      subst h; exact fresh_error h1
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h; exact fresh_error h1
      · simp at h
  | .sum a b, st, r, h => by
    simp only [fresh] at h
    split at h
    · simpa using h.symm
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h; exact fresh_error h1
      · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h; exact fresh_error h1
      · simp at h

theorem rowsInjective_cons {r0 : Row} {rows : List Row} (inj : RowsInjective rows)
    (new : ∀ s ∈ rows, r0.key = s.key → r0.src ≠ s.src ∧ r0.tgt ≠ s.tgt) :
    RowsInjective (r0 :: rows) := by
  intro r hr s hs hk
  rcases List.mem_cons.mp hr with h1 | hr'
  · rcases List.mem_cons.mp hs with h2 | hs'
    · subst h1; subst h2; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · subst h1
      obtain ⟨n1, n2⟩ := new s hs' hk
      exact ⟨fun h => absurd h n1, fun h => absurd h n2⟩
  · rcases List.mem_cons.mp hs with h2 | hs'
    · subst h2
      obtain ⟨n1, n2⟩ := new r hr' hk.symm
      exact ⟨fun h => absurd h.symm n1, fun h => absurd h.symm n2⟩
    · exact inj r hr' s hs' hk

/-- One atom call keeps the invariant and answers with a fitting value. -/
theorem call_good {limit : Nat} {k : AtomKey} {d : Bool} {p q : GVal} {st st' : State}
    (h : call limit k d p st = .ok (q, st')) (good : Good st)
    (fit : Fits (side d k.src k.tgt) p) (below : Below st.next p) :
    Good st' ∧ Fits (side d k.tgt k.src) q ∧ Below st'.next q ∧ st.next ≤ st'.next := by
  unfold call at h
  split at h
  · simp at h
  split at h
  · rename_i hit
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨⟨k', a, b⟩, hr, hk, hin, hout⟩ := lookup_some hit
    simp only at hk
    subst hk
    have hf := good.fit _ hr
    have hb := good.below _ hr
    cases d <;> simp only [Row.input, Row.output] at hin hout <;> subst hin <;> subst hout
    · exact ⟨⟨good.1, good.2, good.3⟩, hf.1, hb.1, Nat.le_refl _⟩
    · exact ⟨⟨good.1, good.2, good.3⟩, hf.2, hb.2, Nat.le_refl _⟩
  · rename_i miss
    split at h
    · simp at h
    · rename_i q' s1 hfresh
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨f1, a1, b1, n1, r1, -, -⟩ := fresh_spec hfresh
      have miss' := lookup_none miss
      refine ⟨⟨?_, ?_, ?_⟩, f1, b1, n1⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · cases d
          · exact ⟨f1, fit⟩
          · exact ⟨fit, f1⟩
        · rw [r1] at hr; exact good.fit r hr
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · cases d
          · exact ⟨b1, Below.mono n1 below⟩
          · exact ⟨Below.mono n1 below, b1⟩
        · rw [r1] at hr
          exact ⟨Below.mono n1 (good.below r hr).1, Below.mono n1 (good.below r hr).2⟩
      · simp only [r1]
        refine rowsInjective_cons good.inj ?_
        intro s hs hk
        have hb := good.below s hs
        have hm := miss' s hs (by simpa using hk.symm)
        cases d
        · exact ⟨(ne_of_below_atLeast hb.1 a1).symm, fun e => hm (by simp [Row.input, ← e,
            Row.make])⟩
        · exact ⟨fun e => hm (by simp [Row.input, ← e, Row.make]),
            (ne_of_below_atLeast hb.2 a1).symm⟩

/-- Generic evaluation keeps the invariant and answers with a fitting value. -/
theorem ev_good {limit : Nat} : ∀ {x y : Code} (w : Map x y) {d : Bool} {p q : GVal}
    {st st' : State}, ev limit w d p st = .ok (q, st') → Good st →
    Fits (side d x y) p → Below st.next p →
    Good st' ∧ Fits (side d y x) q ∧ Below st'.next q ∧ st.next ≤ st'.next := by
  intro x y w
  induction w with
  | id x =>
    intro d p q st st' h good fit below
    simp only [ev, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases d <;> exact ⟨good, fit, below, Nat.le_refl _⟩
  | atom k =>
    intro d p q st st' h good fit below
    exact call_good h good fit below
  | inv e ih =>
    intro d p q st st' h good fit below
    simp only [ev] at h
    cases d
    · exact ih h good fit below
    · exact ih h good fit below
  | comp e g ihe ihg =>
    intro d p q st st' h good fit below
    cases d
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        obtain ⟨g1, f1, b1, n1⟩ := ihg h1 good fit below
        obtain ⟨g2, f2, b2, n2⟩ := ihe h g1 f1 b1
        exact ⟨g2, f2, b2, Nat.le_trans n1 n2⟩
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        obtain ⟨g1, f1, b1, n1⟩ := ihe h1 good fit below
        obtain ⟨g2, f2, b2, n2⟩ := ihg h g1 f1 b1
        exact ⟨g2, f2, b2, Nat.le_trans n1 n2⟩
  | @pair x y u v a b iha ihb =>
    intro d p q st st' h good fit below
    have fit' : Fits (.product (side d x y) (side d u v)) p := by cases d <;> exact fit
    cases fit' with
    | pair fu fv =>
      simp only [ev] at h
      split at h
      · simp at h
      · rename_i u' s1 h1
        split at h
        · simp at h
        · rename_i v' s2 h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨g1, f1, b1, n1⟩ := iha h1 good fu below.1
          obtain ⟨g2, f2, b2, n2⟩ := ihb h2 g1 fv (Below.mono n1 below.2)
          refine ⟨g2, ?_, ⟨Below.mono n2 b1, b2⟩, Nat.le_trans n1 n2⟩
          cases d <;> exact .pair f1 f2
  | @either x y u v a b iha ihb =>
    intro d p q st st' h good fit below
    have fit' : Fits (.sum (side d x y) (side d u v)) p := by cases d <;> exact fit
    cases fit' with
    | inl fu =>
      simp only [ev] at h
      split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, f1, b1, n1⟩ := iha h1 good fu below
        refine ⟨g1, ?_, b1, n1⟩
        cases d <;> exact .inl f1
    | inr fv =>
      simp only [ev] at h
      split at h
      · simp at h
      · rename_i v' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨g1, f1, b1, n1⟩ := ihb h1 good fv below
        refine ⟨g1, ?_, b1, n1⟩
        cases d <;> exact .inr f1

/-! ## Monotonicity and bounds -/

/-- The tag cost of a word: an upper bound on the tags that one evaluation reads. -/
def tagCost : {x y : Code} → Map x y → Nat
  | _, _, .id _ => 0
  | _, _, .atom k => max (sums k.src) (sums k.tgt)
  | _, _, .inv e => tagCost e
  | _, _, .comp e h => tagCost e + tagCost h
  | _, _, .pair a b => tagCost a + tagCost b
  | _, _, .either a b => max (tagCost a) (tagCost b)

/-- The largest number of sum nodes at an endpoint of an atom of the word. -/
def tagBound : {x y : Code} → Map x y → Nat
  | _, _, .id _ => 0
  | _, _, .atom k => max (sums k.src) (sums k.tgt)
  | _, _, .inv e => tagBound e
  | _, _, .comp e h => max (tagBound e) (tagBound h)
  | _, _, .pair a b => max (tagBound a) (tagBound b)
  | _, _, .either a b => max (tagBound a) (tagBound b)

/-- The tag cost is at most `T(w)` times the sum nodes per atom endpoint. -/
theorem tagCost_le : ∀ {x y : Code} (w : Map x y), tagCost w ≤ w.visits * tagBound w := by
  intro x y w
  induction w with
  | id => simp [tagCost]
  | atom => simp [tagCost, tagBound, Map.visits]
  | inv e ih =>
    simp only [tagCost, tagBound, Map.visits]
    calc tagCost e ≤ e.visits * tagBound e := ih
      _ ≤ (1 + e.visits) * tagBound e := Nat.mul_le_mul_right _ (by omega)
  | comp e h ihe ihh =>
    simp only [tagCost, tagBound, Map.visits]
    have h1 := Nat.mul_le_mul_left e.visits (le_max_left (tagBound e) (tagBound h))
    have h2 := Nat.mul_le_mul_left h.visits (le_max_right (tagBound e) (tagBound h))
    calc tagCost e + tagCost h ≤ e.visits * max (tagBound e) (tagBound h) +
          h.visits * max (tagBound e) (tagBound h) := by omega
      _ ≤ (1 + e.visits + h.visits) * max (tagBound e) (tagBound h) := by
          rw [Nat.add_mul, Nat.add_mul]; omega
  | pair a b iha ihb =>
    simp only [tagCost, tagBound, Map.visits]
    have h1 := Nat.mul_le_mul_left a.visits (le_max_left (tagBound a) (tagBound b))
    have h2 := Nat.mul_le_mul_left b.visits (le_max_right (tagBound a) (tagBound b))
    calc tagCost a + tagCost b ≤ a.visits * max (tagBound a) (tagBound b) +
          b.visits * max (tagBound a) (tagBound b) := by omega
      _ ≤ (1 + a.visits + b.visits) * max (tagBound a) (tagBound b) := by
          rw [Nat.add_mul, Nat.add_mul]; omega
  | either a b iha ihb =>
    simp only [tagCost, tagBound, Map.visits]
    have h1 := Nat.mul_le_mul (le_max_left a.visits b.visits)
      (le_max_left (tagBound a) (tagBound b))
    have h2 := Nat.mul_le_mul (le_max_right a.visits b.visits)
      (le_max_right (tagBound a) (tagBound b))
    have h3 : max a.visits b.visits * max (tagBound a) (tagBound b) ≤
        (1 + max a.visits b.visits) * max (tagBound a) (tagBound b) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem call_mono {limit : Nat} {k : AtomKey} {d : Bool} {p q : GVal} {st st' : State}
    (h : call limit k d p st = .ok (q, st')) :
    st.rows <:+ st'.rows ∧ st.tags.length ≤ st'.tags.length + max (sums k.src) (sums k.tgt) ∧
      st'.calls ≤ st.calls + 1 := by
  unfold call at h
  split at h
  · simp at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.suffix_refl _, Nat.le_add_right _ _, Nat.le_refl _⟩
  · split at h
    · simp at h
    · rename_i q' s1 hfresh
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, -, -, -, r1, c1, t1⟩ := fresh_spec hfresh
      refine ⟨by rw [r1]; exact List.suffix_cons _ _, ?_, by simp [c1]⟩
      have : sums (side d k.tgt k.src) ≤ max (sums k.src) (sums k.tgt) := by
        cases d
        · exact le_max_left _ _
        · exact le_max_right _ _
      simp only; omega

/-- Rows only grow; the run reads at most `tagCost w` tags and makes at most `T(w)` calls. -/
theorem ev_mono {limit : Nat} : ∀ {x y : Code} (w : Map x y) {d : Bool} {p q : GVal}
    {st st' : State}, ev limit w d p st = .ok (q, st') →
    st.rows <:+ st'.rows ∧ st.tags.length ≤ st'.tags.length + tagCost w ∧
      st'.calls ≤ st.calls + w.visits := by
  intro x y w
  induction w with
  | id =>
    intro d p q st st' h
    simp only [ev, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.suffix_refl _, by simp [tagCost], by simp [Map.visits]⟩
  | atom k =>
    intro d p q st st' h
    obtain ⟨a, b, c⟩ := call_mono h
    exact ⟨a, by simpa [tagCost] using b, by simpa [Map.visits] using c⟩
  | inv e ih =>
    intro d p q st st' h
    simp only [ev] at h
    obtain ⟨a, b, c⟩ := ih h
    exact ⟨a, by simpa [tagCost] using b, by simp only [Map.visits]; omega⟩
  | comp e g ihe ihg =>
    intro d p q st st' h
    cases d
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        obtain ⟨a1, b1, c1⟩ := ihg h1
        obtain ⟨a2, b2, c2⟩ := ihe h
        exact ⟨a1.trans a2, by simp only [tagCost]; omega, by simp only [Map.visits]; omega⟩
    · simp only [ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        obtain ⟨a1, b1, c1⟩ := ihe h1
        obtain ⟨a2, b2, c2⟩ := ihg h
        exact ⟨a1.trans a2, by simp only [tagCost]; omega, by simp only [Map.visits]; omega⟩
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
          obtain ⟨a1, b1, c1⟩ := iha h1
          obtain ⟨a2, b2, c2⟩ := ihb h2
          exact ⟨a1.trans a2, by simp only [tagCost]; omega, by simp only [Map.visits]; omega⟩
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
        obtain ⟨a1, b1, c1⟩ := iha h1
        refine ⟨a1, ?_, ?_⟩
        · have := le_max_left (tagCost a) (tagCost b)
          simp only [tagCost]; omega
        · have := le_max_left a.visits b.visits
          simp only [Map.visits]; omega
    · split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, b1, c1⟩ := ihb h1
        refine ⟨a1, ?_, ?_⟩
        · have := le_max_right (tagCost a) (tagCost b)
          simp only [tagCost]; omega
        · have := le_max_right a.visits b.visits
          simp only [Map.visits]; omega

theorem call_error {limit : Nat} {k : AtomKey} {d : Bool} {p : GVal} {st : State}
    {r : Refusal} (h : call limit k d p st = .error r) : r = .limit ∨ r = .tagsExhausted := by
  unfold call at h
  split at h
  · simp only [Except.error.injEq] at h
    exact .inl h.symm
  split at h
  · simp at h
  · split at h
    · rename_i r1 h1
      simp only [Except.error.injEq] at h
      subst h
      exact .inr (fresh_error h1)
    · simp at h

/-- Generic evaluation of a fitting value never refuses as `malformed`. -/
theorem ev_not_malformed {limit : Nat} : ∀ {x y : Code} (w : Map x y) {d : Bool} {p : GVal}
    {st : State} {r : Refusal}, ev limit w d p st = .error r → Good st →
    Fits (side d x y) p → Below st.next p → r ≠ .malformed := by
  intro x y w
  induction w with
  | id => intro d p st r h; simp [ev] at h
  | atom k =>
    intro d p st r h _ _ _
    rcases call_error h with rfl | rfl <;> simp
  | inv e ih =>
    intro d p st r h good fit below
    simp only [ev] at h
    cases d
    · exact ih h good fit below
    · exact ih h good fit below
  | comp e g ihe ihg =>
    intro d p st r h good fit below
    cases d
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact ihg h1 good fit below
      · rename_i m s1 h1
        obtain ⟨g1, f1, b1, -⟩ := ev_good g h1 good fit below
        exact ihe h g1 f1 b1
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact ihe h1 good fit below
      · rename_i m s1 h1
        obtain ⟨g1, f1, b1, -⟩ := ev_good e h1 good fit below
        exact ihg h g1 f1 b1
  | @pair x y u v a b iha ihb =>
    intro d p st r h good fit below
    have fit' : Fits (.product (side d x y) (side d u v)) p := by cases d <;> exact fit
    cases fit' with
    | pair fu fv =>
      simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact iha h1 good fu below.1
      · rename_i u' s1 h1
        obtain ⟨g1, -, -, n1⟩ := ev_good a h1 good fu below.1
        split at h
        · rename_i r2 h2
          simp only [Except.error.injEq] at h
          subst h
          exact ihb h2 g1 fv (Below.mono n1 below.2)
        · simp at h
  | @either x y u v a b iha ihb =>
    intro d p st r h good fit below
    have fit' : Fits (.sum (side d x y) (side d u v)) p := by cases d <;> exact fit
    cases fit' with
    | inl fu =>
      simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact iha h1 good fu below
      · simp at h
    | inr fv =>
      simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact ihb h1 good fv below
      · simp at h

/-- An evaluation refuses at the call limit only if `T(w)` more calls exceed it. -/
theorem ev_limit {limit : Nat} : ∀ {x y : Code} (w : Map x y) {d : Bool} {p : GVal}
    {st : State}, ev limit w d p st = .error .limit → limit < st.calls + w.visits := by
  intro x y w
  induction w with
  | id => intro d p st h; simp [ev] at h
  | atom k =>
    intro d p st h
    simp only [ev] at h
    unfold call at h
    split at h
    · simp only [Map.visits]; omega
    split at h
    · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        exact absurd (fresh_error h1) (by decide)
      · simp at h
  | inv e ih =>
    intro d p st h
    simp only [ev] at h
    have := ih h
    simp only [Map.visits]; omega
  | comp e g ihe ihg =>
    intro d p st h
    cases d
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        have := ihg h1
        simp only [Map.visits]; omega
      · rename_i m s1 h1
        have := ihe h
        have := (ev_mono g h1).2.2
        simp only [Map.visits]; omega
    · simp only [ev] at h
      split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        have := ihe h1
        simp only [Map.visits]; omega
      · rename_i m s1 h1
        have := ihg h
        have := (ev_mono e h1).2.2
        simp only [Map.visits]; omega
  | pair a b iha ihb =>
    intro d p st h
    cases p <;> simp only [ev] at h
    · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        have := iha h1
        simp only [Map.visits]; omega
      · rename_i u' s1 h1
        split at h
        · rename_i r2 h2
          simp only [Except.error.injEq] at h
          subst h
          have := ihb h2
          have := (ev_mono a h1).2.2
          simp only [Map.visits]; omega
        · simp at h
    · simp at h
    · simp at h
  | either a b iha ihb =>
    intro d p st h
    cases p <;> simp only [ev] at h
    · simp at h
    · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        have := iha h1
        have := le_max_left a.visits b.visits
        simp only [Map.visits]; omega
      · simp at h
    · split at h
      · rename_i r1 h1
        simp only [Except.error.injEq] at h
        subst h
        have := ihb h1
        have := le_max_right a.visits b.visits
        simp only [Map.visits]; omega
      · simp at h

/-! ## Finished runs -/

/-- A finished run: its state is good, start and end fit `x`, every tag is read, at most
`sums x + tagCost w` tags exist, and at most `T(w)` calls ran. -/
theorem run_spec {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat} {o : Outcome}
    (h : run w tags limit = .ok o) :
    Good o.state ∧ Fits x o.start ∧ Fits x o.finish ∧ o.state.tags = [] ∧
      tags.length ≤ sums x + tagCost w ∧ o.state.calls ≤ w.visits := by
  unfold run at h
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
        obtain ⟨f0, -, b0, -, r0, c0, t0⟩ := fresh_spec hfr
        have g0 : Good st := ⟨by simp [r0, State.init, RowsFit], by simp [r0, State.init,
          RowsBelow], by simp [r0, State.init, RowsInjective]⟩
        obtain ⟨g1, f1, -, -⟩ := ev_good w hev g0 f0 b0
        obtain ⟨-, t1, c1⟩ := ev_mono w hev
        refine ⟨g1, f0, f1, htags, ?_, ?_⟩
        · simp only [State.init, htags, List.length_nil] at t0 t1
          omega
        · show st2.calls ≤ w.visits
          simp only [State.init] at c0
          omega
      · simp at h

/-- `NotInjective` cannot occur: every finished table is a partial injection per key. -/
theorem rows_injective {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o : Outcome} (h : run w tags limit = .ok o) : RowsInjective o.state.rows :=
  (run_spec h).1.inj

/-- Per key, a hit has one answer: rows with one key and one query agree. -/
theorem rows_functional {rows : List Row} (inj : RowsInjective rows) {r s : Row}
    (hr : r ∈ rows) (hs : s ∈ rows) (hk : r.key = s.key) (d : Bool)
    (hin : r.input d = s.input d) : r.output d = s.output d := by
  cases d
  · exact (inj r hr s hs hk).mpr hin
  · exact (inj r hr s hs hk).mp hin

/-- The run is a function of the word, the transcript and the limit. -/
theorem run_deterministic {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o o' : Outcome} (h : run w tags limit = .ok o) (h' : run w tags limit = .ok o') :
    o = o' := by
  rw [h] at h'
  exact Except.ok.inj h'

/-- The transcript of a finished run has at most `sums x + T(w) * tagBound w` tags. -/
theorem tags_length_le {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o : Outcome} (h : run w tags limit = .ok o) :
    tags.length ≤ sums x + w.visits * tagBound w :=
  Nat.le_trans (run_spec h).2.2.2.2.1 (Nat.add_le_add_left (tagCost_le w) _)

/-- The run never refuses as `malformed`. -/
theorem run_not_malformed {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat) :
    run w tags limit ≠ .error .malformed := by
  intro h
  unfold run at h
  split at h
  · rename_i r hfr
    simp only [Except.error.injEq] at h
    subst h
    exact absurd (fresh_error hfr) (by decide)
  · rename_i start st hfr
    split at h
    · rename_i r hev
      simp only [Except.error.injEq] at h
      subst h
      obtain ⟨f0, -, b0, -, r0, -, -⟩ := fresh_spec hfr
      have g0 : Good st := ⟨by simp [r0, State.init, RowsFit], by simp [r0, State.init,
        RowsBelow], by simp [r0, State.init, RowsInjective]⟩
      exact ev_not_malformed w hev g0 f0 b0 rfl
    · split at h <;> simp at h

/-- With `T(w)` calls allowed, the run never refuses at the limit. -/
theorem run_not_limit {x : Code} (w : Map x x) (tags : List Bool) {limit : Nat}
    (enough : w.visits ≤ limit) : run w tags limit ≠ .error .limit := by
  intro h
  unfold run at h
  split at h
  · rename_i r hfr
    simp only [Except.error.injEq] at h
    subst h
    exact absurd (fresh_error hfr) (by decide)
  · rename_i start st hfr
    split at h
    · rename_i r hev
      simp only [Except.error.injEq] at h
      subst h
      obtain ⟨-, -, -, -, -, c0, -⟩ := fresh_spec hfr
      have := ev_limit w hev
      simp only [State.init] at c0
      omega
    · split at h <;> simp at h

end Generic

/-! ## Completion to a countable model -/

/-- The label carrier: every width gets the natural numbers. -/
abbrev Labels : Nat → Type := fun _ => Nat

/-- Read a generic value as a value over labels. A value that does not fit gets a default. -/
def toVal : (X : Code) → GVal → Val Labels X
  | .fin _, .leaf _ l => (l : Nat)
  | .fin _, .pair _ _ => (0 : Nat)
  | .fin _, .inl _ => (0 : Nat)
  | .fin _, .inr _ => (0 : Nat)
  | .product a b, .pair u v => (toVal a u, toVal b v)
  | .product a b, .leaf _ _ => (toVal a (.leaf 0 0), toVal b (.leaf 0 0))
  | .product a b, .inl _ => (toVal a (.leaf 0 0), toVal b (.leaf 0 0))
  | .product a b, .inr _ => (toVal a (.leaf 0 0), toVal b (.leaf 0 0))
  | .sum a _, .inl u => .inl (toVal a u)
  | .sum _ b, .inr v => .inr (toVal b v)
  | .sum a _, .leaf _ _ => .inl (toVal a (.leaf 0 0))
  | .sum a _, .pair _ _ => .inl (toVal a (.leaf 0 0))

/-- On fitting values, `toVal` is injective. -/
theorem toVal_inj {X : Code} {u v : GVal} (hu : Fits X u) (hv : Fits X v)
    (h : toVal X u = toVal X v) : u = v := by
  induction hu generalizing v with
  | leaf n l =>
    cases hv with
    | leaf _ l' =>
      have : l = l' := h
      rw [this]
  | pair _ _ ih1 ih2 =>
    cases hv with
    | pair fu fv =>
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [ih1 fu h1, ih2 fv h2]
  | inl _ ih =>
    cases hv with
    | inl fu =>
      rw [ih fu (Sum.inl.inj h)]
    | inr _ => simp [toVal] at h
  | inr _ ih =>
    cases hv with
    | inl _ => simp [toVal] at h
    | inr fv =>
      rw [ih fv (Sum.inr.inj h)]

/-- Every code over labels is equivalent to the natural numbers. -/
def natVal : (X : Code) → Val Labels X ≃ Nat
  | .fin _ => Equiv.refl Nat
  | .sum a b => (Equiv.sumCongr (natVal a) (natVal b)).trans Equiv.natSumNatEquivNat
  | .product a b => (Equiv.prodCongr (natVal a) (natVal b)).trans Nat.pairEquiv

/-- A finite list of pairs that is a partial injection. -/
def PartialInj {α β : Type} (l : List (α × β)) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, (p.1 = q.1 ↔ p.2 = q.2)

/-- A finite partial injection between equipotent types extends to a bijection. The proof
composes with one transposition per pair; it needs no cardinal arithmetic. -/
theorem exists_equiv_extending {α β : Type} (e : α ≃ β) :
    ∀ l : List (α × β), PartialInj l → ∃ g : α ≃ β, ∀ p ∈ l, g p.1 = p.2
  | [], _ => ⟨e, by simp⟩
  | (a, b) :: l, h => by
    classical
    obtain ⟨g, hg⟩ := exists_equiv_extending e l
      (fun p hp q hq => h p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
    refine ⟨g.trans (Equiv.swap (g a) b), ?_⟩
    rintro ⟨a', b'⟩ hp
    rcases List.mem_cons.mp hp with hp | hp
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp
    · have hp2 : g a' = b' := hg _ hp
      have iff := h (a', b') (List.mem_cons_of_mem _ hp) (a, b) (List.mem_cons_self ..)
      simp only [Equiv.trans_apply]
      by_cases ha : a' = a
      · have hb : b' = b := iff.mp ha
        subst ha; subst hb
        rw [hp2, Equiv.swap_self, Equiv.refl_apply]
      · have hb : b' ≠ b := fun e' => ha (iff.mpr e')
        rw [hp2]
        exact Equiv.swap_apply_of_ne_of_ne (fun e' => ha (g.injective (hp2.trans e'))) hb

/-- The table of one key, read over labels. -/
def keyTable (rows : List Row) (k : AtomKey) : List (Val Labels k.src × Val Labels k.tgt) :=
  (rows.filter fun r => decide (r.key = k)).map fun r => (toVal k.src r.src, toVal k.tgt r.tgt)

theorem keyTable_partialInj {rows : List Row} (fit : Generic.RowsFit rows)
    (inj : Generic.RowsInjective rows) (k : AtomKey) : PartialInj (keyTable rows k) := by
  intro p hp q hq
  simp only [keyTable, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp hq
  obtain ⟨r, ⟨hr, hrk⟩, rfl⟩ := hp
  obtain ⟨s, ⟨hs, hsk⟩, rfl⟩ := hq
  have fr := fit r hr
  have fs := fit s hs
  rw [hrk] at fr
  rw [hsk] at fs
  have hiff := inj r hr s hs (hrk.trans hsk.symm)
  show toVal k.src r.src = toVal k.src s.src ↔ toVal k.tgt r.tgt = toVal k.tgt s.tgt
  constructor
  · intro e; rw [hiff.mp (toVal_inj fr.1 fs.1 e)]
  · intro e; rw [hiff.mpr (toVal_inj fr.2 fs.2 e)]

/-- The countable model of a table family: each key gets a bijection on labels that extends
its table. -/
noncomputable def Model.ofRows (rows : List Row) (fit : Generic.RowsFit rows)
    (inj : Generic.RowsInjective rows) : Model where
  carrier := Labels
  atom k := Classical.choose (exists_equiv_extending ((natVal k.src).trans (natVal k.tgt).symm)
    (keyTable rows k) (keyTable_partialInj fit inj k))

/-- The completed model agrees with every row. -/
theorem Model.ofRows_atom {rows : List Row} (fit : Generic.RowsFit rows)
    (inj : Generic.RowsInjective rows) {r : Row} (hr : r ∈ rows) :
    (Model.ofRows rows fit inj).atom r.key (toVal r.key.src r.src) = toVal r.key.tgt r.tgt :=
  Classical.choose_spec (exists_equiv_extending ((natVal r.key.src).trans
    (natVal r.key.tgt).symm) (keyTable rows r.key) (keyTable_partialInj fit inj r.key))
    (toVal r.key.src r.src, toVal r.key.tgt r.tgt)
    (by simp only [keyTable, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨r, ⟨hr, rfl⟩, rfl⟩)

/-- A model over labels that agrees with every row of a run agrees with the run on every
queried point. -/
theorem eval_agrees {limit : Nat} (atom : (k : AtomKey) → Val Labels k.src ≃ Val Labels k.tgt)
    (R : List Row)
    (agree : ∀ r ∈ R, atom r.key (toVal r.key.src r.src) = toVal r.key.tgt r.tgt) :
    ∀ {x y : Code} (w : Map x y) {d : Bool} {p q : GVal} {st st' : Generic.State},
      Generic.ev limit w d p st = .ok (q, st') → (∀ r ∈ st'.rows, r ∈ R) →
      (d = true → (Model.eval ⟨Labels, atom⟩ w) (toVal x p) = toVal y q) ∧
      (d = false → (Model.eval ⟨Labels, atom⟩ w).symm (toVal y p) = toVal x q) := by
  intro x y w
  induction w with
  | id =>
    intro d p q st st' h _
    simp only [Generic.ev, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | atom k =>
    intro d p q st st' h sub
    simp only [Generic.ev] at h
    unfold Generic.call at h
    split at h
    · simp at h
    split at h
    · rename_i hit
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨k', a, b⟩, hr, hk, hin, hout⟩ := Generic.lookup_some hit
      simp only at hk
      subst hk
      have ag := agree _ (sub _ hr)
      simp only at ag
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · subst hd
        simp only [Row.input, Row.output] at hin hout
        subst hin; subst hout
        exact ag
      · subst hd
        simp only [Row.input, Row.output] at hin hout
        subst hin; subst hout
        exact (Equiv.symm_apply_eq _).mpr ag.symm
    · split at h
      · simp at h
      · rename_i q' s1 hfresh
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ag := agree _ (sub _ (List.mem_cons_self ..))
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · subst hd
          exact ag
        · subst hd
          exact (Equiv.symm_apply_eq _).mpr ag.symm
  | inv e ih =>
    intro d p q st st' h sub
    simp only [Generic.ev] at h
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · subst hd
      exact (ih h sub).2 rfl
    · subst hd
      simp only [Model.eval, Equiv.symm_symm]
      exact (ih h sub).1 rfl
  | comp e g ihe ihg =>
    intro d p q st st' h sub
    cases d
    · simp only [Generic.ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        have sub1 : ∀ r ∈ s1.rows, r ∈ R := fun r hr =>
          sub r ((Generic.ev_mono e h).1.subset hr)
        refine ⟨fun hd => absurd hd (by decide), fun _ => ?_⟩
        simp only [Model.eval, Equiv.symm_trans_apply]
        rw [(ihg h1 sub1).2 rfl]
        exact (ihe h sub).2 rfl
    · simp only [Generic.ev] at h
      split at h
      · simp at h
      · rename_i m s1 h1
        have sub1 : ∀ r ∈ s1.rows, r ∈ R := fun r hr =>
          sub r ((Generic.ev_mono g h).1.subset hr)
        refine ⟨fun _ => ?_, fun hd => absurd hd (by decide)⟩
        simp only [Model.eval, Equiv.trans_apply]
        rw [(ihe h1 sub1).1 rfl]
        exact (ihg h sub).1 rfl
  | pair a b iha ihb =>
    intro d p q st st' h sub
    cases p <;> simp only [Generic.ev] at h
    · simp at h
    · split at h
      · simp at h
      · rename_i u' s1 h1
        split at h
        · simp at h
        · rename_i v' s2 h2
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have sub1 : ∀ r ∈ s1.rows, r ∈ R := fun r hr =>
            sub r ((Generic.ev_mono b h2).1.subset hr)
          refine ⟨fun hd => ?_, fun hd => ?_⟩
          · subst hd
            exact Prod.ext ((iha h1 sub1).1 rfl) ((ihb h2 sub).1 rfl)
          · subst hd
            exact Prod.ext ((iha h1 sub1).2 rfl) ((ihb h2 sub).2 rfl)
    · simp at h
    · simp at h
  | either a b iha ihb =>
    intro d p q st st' h sub
    cases p <;> simp only [Generic.ev] at h
    · simp at h
    · simp at h
    · split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · subst hd
          exact congrArg Sum.inl ((iha h1 sub).1 rfl)
        · subst hd
          exact congrArg Sum.inl ((iha h1 sub).2 rfl)
    · split at h
      · simp at h
      · rename_i u' s1 h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · subst hd
          exact congrArg Sum.inr ((ihb h1 sub).1 rfl)
        · subst hd
          exact congrArg Sum.inr ((ihb h1 sub).2 rfl)

/-- The countable model of a finished run. -/
noncomputable def Model.ofRun {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o : Generic.Outcome} (h : Generic.run w tags limit = .ok o) : Model :=
  Model.ofRows o.state.rows (Generic.run_spec h).1.fit (Generic.run_spec h).1.inj

/-- The model of a run agrees with every row of the run. -/
theorem Model.ofRun_atom {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o : Generic.Outcome} (h : Generic.run w tags limit = .ok o) {r : Row}
    (hr : r ∈ o.state.rows) :
    (Model.ofRun h).atom r.key (toVal r.key.src r.src) = toVal r.key.tgt r.tgt :=
  Model.ofRows_atom _ _ hr

/-- The model of a run maps the start to the end of the run. -/
theorem Model.ofRun_eval {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    {o : Generic.Outcome} (h : Generic.run w tags limit = .ok o) :
    (Model.ofRun h).eval w (toVal x o.start) = toVal x o.finish := by
  have h' := h
  unfold Generic.run at h'
  split at h'
  · simp at h'
  · rename_i start st hfr
    split at h'
    · simp at h'
    · rename_i finish st2 hev
      split at h'
      · simp only [Except.ok.injEq] at h'
        subst h'
        exact (eval_agrees (Model.ofRun h).atom _ (fun r hr => Model.ofRun_atom h hr) w hev
          (fun r hr => hr)).1 rfl
      · simp at h'

/-- Soundness of the tag witness. A finished run that moves its start proves structural
nonidentity. -/
theorem tagWitness_sound {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat)
    (o : Generic.Outcome) (finished : Generic.run w tags limit = .ok o)
    (moved : o.start ≠ o.finish) : ¬ StrEq w (Map.id x) := by
  obtain ⟨-, fs, ff, -⟩ := Generic.run_spec finished
  refine moves_not_strEq (Model.ofRun finished) w (toVal x o.start) ?_
  rw [Model.ofRun_eval finished]
  exact fun e => moved (toVal_inj fs ff e.symm)

/-- A witness that passes the check proves structural nonidentity. -/
theorem validate_sound {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat)
    (o : Generic.Outcome) (ok : Generic.validate w tags limit = .ok o) :
    ¬ StrEq w (Map.id x) := by
  unfold Generic.validate at ok
  split at ok
  · simp at ok
  · rename_i o' hrun
    split at ok
    · simp at ok
    · rename_i hne
      simp only [Except.ok.injEq] at ok
      subst ok
      exact tagWitness_sound w tags limit o' hrun hne

/-- The Boolean form of the witness check. -/
def Generic.accepts {x : Code} (w : Map x x) (tags : List Bool) (limit : Nat) : Bool :=
  match Generic.validate w tags limit with
  | .ok _ => true
  | .error _ => false

/-- An accepted transcript proves structural nonidentity. -/
theorem accepts_sound {x : Code} {w : Map x x} {tags : List Bool} {limit : Nat}
    (h : Generic.accepts w tags limit = true) : ¬ StrEq w (Map.id x) := by
  unfold Generic.accepts at h
  split at h
  · rename_i o ho
    exact validate_sound w tags limit o ho
  · simp at h

/-- A structural identity fixes the start of every finished run. -/
theorem run_fixed_of_strEq {x : Code} {w : Map x x} (hw : StrEq w (Map.id x))
    {tags : List Bool} {limit : Nat} {o : Generic.Outcome}
    (finished : Generic.run w tags limit = .ok o) : o.start = o.finish :=
  Classical.byContradiction fun moved => tagWitness_sound w tags limit o finished moved hw

end Minerva.Affect.DependentCode.TypedWitness

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Val' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Val

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.eval

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.respects

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.moves_not_strEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.moves_not_strEq

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.GVal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.GVal

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Fits' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Fits

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Below' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Below

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.AtLeast' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.AtLeast

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Below.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Below.mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.AtLeast.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.AtLeast.mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.not_below_and_atLeast' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.not_below_and_atLeast

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.ne_of_below_atLeast' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.ne_of_below_atLeast

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Row' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Row

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Row.input' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Row.input

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Row.output' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Row.output

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Row.make' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Row.make

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Row.make_key' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Row.make_key

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.side

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.sums' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.sums

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.Refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.Refusal

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.State' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.State

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.State.init' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.State.init

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.lookup

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.fresh' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.fresh

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.call' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.call

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.ev' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.ev

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.Outcome

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.run

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.validate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.validate

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.RowsFit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.RowsFit

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.RowsBelow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.RowsBelow

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.RowsInjective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.RowsInjective

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.Good' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.Good

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.lookup_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.lookup_some

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.lookup_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.lookup_none

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.fresh_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.fresh_spec

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.fresh_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.fresh_error

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.rowsInjective_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.rowsInjective_cons

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.call_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.call_good

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.ev_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.ev_good

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.tagCost' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.tagCost

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.tagBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.tagBound

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.tagCost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.tagCost_le

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.call_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.call_mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.ev_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.ev_mono

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.call_error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.call_error

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.ev_not_malformed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.ev_not_malformed

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.ev_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.ev_limit

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.run_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.run_spec

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.rows_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.rows_injective

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.rows_functional' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.rows_functional

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.run_deterministic' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.run_deterministic

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.tags_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.tags_length_le

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.run_not_malformed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.run_not_malformed

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.run_not_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.run_not_limit

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Labels' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Labels

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.toVal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.toVal

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.toVal_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.toVal_inj

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.natVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.natVal

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.PartialInj' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.PartialInj

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.exists_equiv_extending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.exists_equiv_extending

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.keyTable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.keyTable

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.keyTable_partialInj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.keyTable_partialInj

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.ofRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.ofRows

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.ofRows_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.ofRows_atom

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.eval_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.eval_agrees

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.ofRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.ofRun

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.ofRun_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.ofRun_atom

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Model.ofRun_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Model.ofRun_eval

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.tagWitness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.tagWitness_sound

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.validate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.validate_sound

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Generic.accepts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Generic.accepts

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.accepts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.accepts_sound

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.run_fixed_of_strEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.run_fixed_of_strEq

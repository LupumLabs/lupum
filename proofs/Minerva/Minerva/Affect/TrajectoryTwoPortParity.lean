import Minerva.Affect.TrajectoryTwoPortCode

/-!
# The parity fixture with owner codes over three valuations

This module is the parity fixture (report lines 471-525; packet `plain_fixture`) with
the owner-code basis of `Minerva.Affect.TrajectoryTwoPortCode`. It runs LP1 to LP5 over three
valuations, so the view equation LP4 compares rows across valuations.

* The model. Labels `a` and `c`; events `use l` and `dispose l`. A `Row` gives one cell at each
  of `i.F`, `i.D`, `j.F`, `j.D` (720 rows, 12 all-normal rows). A normal `i.F` cell carries the
  reply `b` and the hidden `n` in {0, 1, 2}; its body has the word `use(K_i)^n`, the declared
  observation `o = n mod 2`, the bundle and the residual `K_i`. `body ν Φ e` is the body at a
  valuation: `v0` has `K_i = {a}` and `K_j = ∅`; `v1` has `K_i = K_j = ∅`; `v2` has `K_i = {a}`,
  `K_j = {c}` and the abnormal `j` word `use(c)`. A fault strands the capture (policy
  `P(K, X) ↔ X ⊆ K`).
* `Raw` (745 members, `raw_count`): return, or enter one coordinate, branch on its delivered
  case, and then return or make one request of the other owner. A raw `i.F` branch reads
  `(b, n)`. `Source` (97 members, `source_count`): the `i.F` branch reads `(b, o)`.
  `Source.toRaw` reads `n` only through `o`. `run`: the evaluator. `cutAnswer`: the literal cut
  along a request list.
* `mark x s`, `orderRow`, `schedule`: the owner codes of `TrajectoryTwoPortCode` with one column
  per owner (`F ↦ R`, `D ↦ V`). `LegalProbe`: LP1 to LP5. LP4 compares every two all-normal
  rows at every two valuations; the root view is constant.
* `schedule_run` (report Lemmas 1 and 2), `run_eq_cutAnswer` (Lemma 3), and so
  `legalProbe_run`: each raw family passes LP1, LP2, LP3 and LP5, and LegalProbe is the view
  test `LP4idx` on the request lists.
* `legalProbe_source`, `legalProbe_raw_iff`, `accepted_count`: each source passes, a raw
  candidate passes if and only if it has the family of a source, and 97 of the 745 pass.
* Pins. `zeroOnly_rejected`: the zero-only mutant fails LP4 at `n = 0` against `n = 2` with
  equal `b`; its legal separator gives `Refuse({a}, ε)` against `Diverge({a}, use(a)·use(a))`.
  `bBranch_admitted`: a branch on `b` under constant `o` passes. `evenOdd_words`: the even and
  odd selector keeps distinct words in one parity class. `erase_rejected`: erasing `use(a)` from
  abnormal answers fails LP5 at `v2` with a witness at `n = 1` that keeps `use(c)`; at `n = 0`
  the erasure changes nothing. `strand_rejected`: erasing the stranded set fails LP5.
  `merge_rejected`: a refusal merged into a fault fails LP2. `cross_single`, `cross_view`:
  a family that is `i.F; return` at `v0` and `v2` and `i.D; return` at `v1` passes every clause
  at one valuation and fails the cross-valuation head equation.
* `lp4_needed`, `cross_needed`: without LP4, or with LP4 at one valuation only, the predicate is
  not complete.

Non-claims. The fixture is finite: `n` is at most 2, and the rows are a product of finite cells.
There is no capture model over `T` (the bodies are not elements of `T`; that is slice L3), no
arbitrary `n`, no renewed owner generation and no composition. At `v2` the `j` code markers
carry the word `use(c)`, so `v2` is outside the silent-marker hypothesis of the report; the
clauses are computed directly and do not use it. The test is an extensional predicate on
families; it is not a judgment on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortParity

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation (Coord coords Tag)
open Minerva.Affect.TrajectoryTwoPortRelationComplete (mem_coords)
open Minerva.Affect.TrajectoryTwoPortCut (coordOf)
open Minerva.Affect.TrajectoryTwoPortCode (decode sameView viewPair)

/-! ## Labels, valuations and cells -/

/-- The two labels. -/
inductive Label
  | a
  | c
  deriving DecidableEq

/-- Path events. -/
inductive Event
  | use (l : Label)
  | dispose (l : Label)
  deriving DecidableEq

/-- The valuations: `v0` with `K_i = {a}`, `v1` with empty captures, `v2` with `K_i = {a}`,
`K_j = {c}` and the abnormal `j` word `use(c)`. -/
inductive Val
  | v0
  | v1
  | v2
  deriving DecidableEq

/-- The three valuations. -/
def allVals : List Val := [.v0, .v1, .v2]

theorem mem_allVals (ν : Val) : ν ∈ allVals := by
  cases ν <;> decide

/-- The capture of an owner. -/
def cap : Val → Ident → List Label
  | .v0, .i => [.a]
  | .v0, .j => []
  | .v1, _ => []
  | .v2, .i => [.a]
  | .v2, .j => [.c]

/-- The word of an abnormal body. -/
def abWord : Val → Ident → List Event
  | .v2, .j => [.use .c]
  | _, _ => []

/-- An `i.F` cell: a normal body with reply `b` and hidden `n`, or an abnormal tag. -/
inductive CellF
  | n (b : Bool) (k : Fin 3)
  | ab (t : Tag)
  deriving DecidableEq

/-- A `j.F` cell. -/
inductive CellB
  | n (b : Bool)
  | ab (t : Tag)
  deriving DecidableEq

/-- A discard cell. -/
inductive CellU
  | n
  | ab (t : Tag)
  deriving DecidableEq

/-- A row: one cell at each coordinate. -/
structure Row where
  iF : CellF
  iD : CellU
  jF : CellB
  jD : CellU
  deriving DecidableEq

/-- A delivered datum: the reply `b` and the observation `o`. -/
abbrev Datum := Option Bool × Option Bool

/-- A body answer. -/
structure Body where
  stop : Option Tag
  word : List Event
  residual : List Label
  datum : Datum
  bundle : Bool
  stranded : List Label

/-- The declared observation `n mod 2`. -/
def parity (k : Fin 3) : Bool := decide (k.val % 2 = 1)

/-- `use(K)^n`. -/
def useWord (K : List Label) : Nat → List Event
  | 0 => []
  | n + 1 => K.map .use ++ useWord K n

/-- An abnormal body of owner `x`: the abnormal word, the capture as residual, and the capture as
stranded set for a fault. -/
def abBody (ν : Val) (x : Ident) (t : Tag) : Body :=
  ⟨some t, abWord ν x, cap ν x, (none, none), false, if t = .Q then cap ν x else []⟩

/-- The body at a coordinate. -/
def body (ν : Val) (Φ : Row) : Coord → Body
  | .iF => match Φ.iF with
    | .n b k => ⟨none, useWord (cap ν .i) k.val, cap ν .i, (some b, some (parity k)), true, []⟩
    | .ab t => abBody ν .i t
  | .iD => match Φ.iD with
    | .n => ⟨none, (cap ν .i).map .dispose, [], (none, none), false, []⟩
    | .ab t => abBody ν .i t
  | .jF => match Φ.jF with
    | .n b => ⟨none, (cap ν .j).map .dispose, [], (some b, none), false, []⟩
    | .ab t => abBody ν .j t
  | .jD => match Φ.jD with
    | .n => ⟨none, (cap ν .j).map .dispose, [], (none, none), false, []⟩
    | .ab t => abBody ν .j t

/-- The tag of a cell; `none` is normal. -/
def cellTag (Φ : Row) : Coord → Option Tag
  | .iF => match Φ.iF with
    | .n _ _ => none
    | .ab t => some t
  | .iD => match Φ.iD with
    | .n => none
    | .ab t => some t
  | .jF => match Φ.jF with
    | .n _ => none
    | .ab t => some t
  | .jD => match Φ.jD with
    | .n => none
    | .ab t => some t

/-- The delivered datum of a cell. It does not depend on the valuation. -/
def datumIdx (Φ : Row) : Coord → Datum
  | .iF => match Φ.iF with
    | .n b k => (some b, some (parity k))
    | .ab _ => (none, none)
  | .iD => (none, none)
  | .jF => match Φ.jF with
    | .n b => (some b, none)
    | .ab _ => (none, none)
  | .jD => (none, none)

theorem body_stop (ν : Val) (Φ : Row) (e : Coord) : (body ν Φ e).stop = cellTag Φ e := by
  rcases Φ with ⟨fi, di, fj, dj⟩
  cases e <;> cases fi <;> cases di <;> cases fj <;> cases dj <;> rfl

theorem body_datum (ν : Val) (Φ : Row) (e : Coord) : (body ν Φ e).datum = datumIdx Φ e := by
  rcases Φ with ⟨fi, di, fj, dj⟩
  cases e <;> cases fi <;> cases di <;> cases fj <;> cases dj <;> rfl

/-! ## Rows, completions, answers and the literal cut -/

/-- The abnormal tags. -/
def tags : List Tag := [.R, .Q, .V]

/-- The nine `i.F` cells. -/
def cellsF : List CellF :=
  ([false, true].flatMap fun b => [0, 1, 2].map fun k => CellF.n b k) ++ tags.map .ab

/-- The five `j.F` cells. -/
def cellsB : List CellB := [false, true].map .n ++ tags.map .ab

/-- The four discard cells. -/
def cellsU : List CellU := .n :: tags.map .ab

/-- The 720 rows. -/
def allRows : List Row :=
  cellsF.flatMap fun a => cellsU.flatMap fun b => cellsB.flatMap fun c => cellsU.map fun d =>
    ⟨a, b, c, d⟩

/-- A normal cell. -/
def CellF.isN : CellF → Bool
  | .n _ _ => true
  | .ab _ => false

/-- A normal cell. -/
def CellB.isN : CellB → Bool
  | .n _ => true
  | .ab _ => false

/-- A normal cell. -/
def CellU.isN : CellU → Bool
  | .n => true
  | .ab _ => false

/-- The 12 all-normal rows. -/
def normalRows : List Row :=
  allRows.filter fun Φ => Φ.iF.isN && Φ.iD.isN && Φ.jF.isN && Φ.jD.isN

/-- `a` agrees with `Φ` at each normal cell of `Φ`. -/
def agree (Φ a : Row) : Bool :=
  (!Φ.iF.isN || decide (Φ.iF = a.iF)) && (!Φ.iD.isN || decide (Φ.iD = a.iD)) &&
    (!Φ.jF.isN || decide (Φ.jF = a.jF)) && (!Φ.jD.isN || decide (Φ.jD = a.jD))

/-- The normal completions of `Φ` (report line 149). Equal cells carry equal bodies at every
valuation, word and hidden `n` included. -/
def completions (Φ : Row) : List Row := normalRows.filter (agree Φ)

theorem completions_sub {Φ a : Row} (ha : a ∈ completions Φ) : a ∈ normalRows :=
  (List.mem_filter.mp ha).1

/-- A completed answer: the tag (`none` is normal), the footprint, the word, the replies in
request order, the bundle, the unentered owners and the stranded set. -/
structure Answer where
  stop : Option Tag
  footprint : List Label
  word : List Event
  replies : List Datum
  bundle : Bool
  survivors : List Ident
  stranded : List Label
  deriving DecidableEq

/-- A footprint in label order. -/
def norm (l : List Label) : List Label := [Label.a, .c].filter fun x => decide (x ∈ l)

/-- The state before an entry: live labels, word, replies, bundle and unentered owners. -/
structure State where
  live : List Label
  word : List Event
  replies : List Datum
  bundle : Bool
  rights : List Ident

/-- The initial state: both captures live, both owners unentered. -/
def init (ν : Val) : State := ⟨cap ν .i ++ cap ν .j, [], [], false, [.i, .j]⟩

/-- A canonical return. -/
def finish (st : State) : Answer :=
  ⟨none, norm st.live, st.word, st.replies, st.bundle, st.rights, []⟩

/-- One accepted entry at `e`: take the body at `Φ`, replace the owner's capture by the residual,
and append the word. An abnormal body stops with its tag and stranded set; a normal body records
its datum and bundle and continues with `k`. -/
def enter (ν : Val) (Φ : Row) (e : Coord) (st : State) (k : State → Answer) : Answer :=
  match (body ν Φ e).stop with
  | some t =>
    ⟨some t, norm (st.live.filter (fun l => decide (l ∉ cap ν e.ident)) ++ (body ν Φ e).residual),
      st.word ++ (body ν Φ e).word, [], false, [], (body ν Φ e).stranded⟩
  | none =>
    k ⟨st.live.filter (fun l => decide (l ∉ cap ν e.ident)) ++ (body ν Φ e).residual,
      st.word ++ (body ν Φ e).word, st.replies ++ [(body ν Φ e).datum],
      st.bundle || (body ν Φ e).bundle, st.rights.erase e.ident⟩

/-- The literal cut from a state: enter each listed coordinate in order. -/
def cutGo (ν : Val) (Φ : Row) : List Coord → State → Answer
  | [], st => finish st
  | e :: L, st => enter ν Φ e st (cutGo ν Φ L)

/-- The literal cut along `L` (report lines 230-238). -/
def cutAnswer (L : List Coord) (ν : Val) (Φ : Row) : Answer := cutGo ν Φ L (init ν)

/-- The first abnormal tag along a list. -/
def firstStop (Φ : Row) : List Coord → Option Tag
  | [] => none
  | e :: L => match cellTag Φ e with
    | none => firstStop Φ L
    | some t => some t

theorem stop_cutGo (ν : Val) (Φ : Row) (L : List Coord) (st : State) :
    (cutGo ν Φ L st).stop = firstStop Φ L := by
  induction L generalizing st with
  | nil => rfl
  | cons e L ih =>
    simp only [cutGo, enter, firstStop, ← body_stop ν Φ e]
    cases (body ν Φ e).stop with
    | none => exact ih _
    | some t => rfl

/-! ## Sources and raw candidates -/

/-- A raw candidate. `iF f₀ f₁ f₂ t₀ t₁ t₂` enters `i.F` and follows `f_n` after reply `false`
and `t_n` after reply `true`, where `n` is hidden. A follow-up `none` returns; `some o` enters
the other owner's `o` and returns. -/
inductive Raw
  | ret
  | iF (f₀ f₁ f₂ t₀ t₁ t₂ : Option Op)
  | iD (k : Option Op)
  | jF (kf kt : Option Op)
  | jD (k : Option Op)
  deriving DecidableEq

/-- An admitted source. `iF ff ft tf tt` branches on the delivered `(b, o)`. -/
inductive Source
  | ret
  | iF (ff ft tf tt : Option Op)
  | iD (k : Option Op)
  | jF (kf kt : Option Op)
  | jD (k : Option Op)
  deriving DecidableEq

/-- A source as a raw candidate: the `i.F` branch reads `n` only through `o = n mod 2`. -/
def Source.toRaw : Source → Raw
  | .ret => .ret
  | .iF ff ft tf tt => .iF ff ft ff tf tt tf
  | .iD k => .iD k
  | .jF kf kt => .jF kf kt
  | .jD k => .jD k

/-- The source of a raw candidate whose `i.F` branch is equal at `n = 0` and `n = 2`. -/
def Raw.toSource? : Raw → Option Source
  | .ret => some .ret
  | .iF f₀ f₁ f₂ t₀ t₁ t₂ => if f₀ = f₂ ∧ t₀ = t₂ then some (.iF f₀ f₁ t₀ t₁) else none
  | .iD k => some (.iD k)
  | .jF kf kt => some (.jF kf kt)
  | .jD k => some (.jD k)

/-- The raw `i.F` branch. -/
def pickF (f₀ f₁ f₂ t₀ t₁ t₂ : Option Op) : CellF → Option Op
  | .n b k => match b, k.val with
    | false, 0 => f₀
    | false, 1 => f₁
    | false, _ => f₂
    | true, 0 => t₀
    | true, 1 => t₁
    | true, _ => t₂
  | .ab _ => none

/-- The `j.F` branch. -/
def pickB (kf kt : Option Op) : CellB → Option Op
  | .n false => kf
  | .n true => kt
  | .ab _ => none

/-- After the first entry at owner `x`: return, or enter the other owner and return. -/
def follow (ν : Val) (Φ : Row) (x : Ident) (k : Option Op) (st : State) : Answer :=
  match k with
  | none => finish st
  | some o => enter ν Φ (coordOf x.other o) st finish

/-- The evaluator. -/
def run : Raw → Val → Row → Answer
  | .ret, ν, _ => finish (init ν)
  | .iF f₀ f₁ f₂ t₀ t₁ t₂, ν, Φ =>
    enter ν Φ .iF (init ν) (follow ν Φ .i (pickF f₀ f₁ f₂ t₀ t₁ t₂ Φ.iF))
  | .iD k, ν, Φ => enter ν Φ .iD (init ν) (follow ν Φ .i k)
  | .jF kf kt, ν, Φ => enter ν Φ .jF (init ν) (follow ν Φ .j (pickB kf kt Φ.jF))
  | .jD k, ν, Φ => enter ν Φ .jD (init ν) (follow ν Φ .j k)

/-- The coordinates that `r` requests at `Φ`, in order. An abnormal first cell gives no
follow-up. -/
def requested : Raw → Row → List Coord
  | .ret, _ => []
  | .iF f₀ f₁ f₂ t₀ t₁ t₂, Φ => .iF :: (pickF f₀ f₁ f₂ t₀ t₁ t₂ Φ.iF).toList.map (coordOf .j)
  | .iD k, _ => .iD :: k.toList.map (coordOf .j)
  | .jF kf kt, Φ => .jF :: (pickB kf kt Φ.jF).toList.map (coordOf .i)
  | .jD k, _ => .jD :: k.toList.map (coordOf .i)

/-- The 745 raw candidates. -/
def allRaw : List Raw :=
  .ret :: ((follows.flatMap fun f₀ => follows.flatMap fun f₁ => follows.flatMap fun f₂ =>
    follows.flatMap fun t₀ => follows.flatMap fun t₁ => follows.map fun t₂ =>
      Raw.iF f₀ f₁ f₂ t₀ t₁ t₂) ++
    follows.map Raw.iD ++ (follows.flatMap fun kf => follows.map fun kt => Raw.jF kf kt) ++
    follows.map Raw.jD)

/-- The 97 admitted sources. -/
def allSources : List Source :=
  .ret :: ((follows.flatMap fun ff => follows.flatMap fun ft => follows.flatMap fun tf =>
    follows.map fun tt => Source.iF ff ft tf tt) ++
    follows.map Source.iD ++ (follows.flatMap fun kf => follows.map fun kt => Source.jF kf kt) ++
    follows.map Source.jD)

theorem raw_count : allRaw.length = 745 := by decide +kernel

theorem source_count : allSources.length = 97 := by decide +kernel

theorem allRaw_nodup : allRaw.Nodup := by decide +kernel

theorem allSources_nodup : allSources.Nodup := by decide +kernel

theorem allRows_length : allRows.length = 720 := by decide +kernel

theorem normalRows_length : normalRows.length = 12 := by decide +kernel

theorem mem_allRaw (r : Raw) : r ∈ allRaw := by
  cases r <;> simp [allRaw, mem_follows]

theorem mem_allSources (s : Source) : s ∈ allSources := by
  cases s <;> simp [allSources, mem_follows]

/-! ## Owner codes and the five conditions -/

/-- A family: a completed answer at each valuation and row. -/
abbrev Family := Val → Row → Answer

/-- The owner-code marker: owner `x` refuses at `x.F` and diverges at `x.D`. -/
def mark : Ident → Row → Row
  | .i, s => { s with iF := .ab .R, iD := .ab .V }
  | .j, s => { s with jF := .ab .R, jD := .ab .V }

/-- The order row: each `i` cell refuses and each `j` cell diverges. -/
def orderRow : Row := ⟨.ab .R, .ab .R, .ab .V, .ab .V⟩

/-- The decoded request list of `c` at valuation `ν` and the all-normal row `s`. -/
def schedule (c : Family) (ν : Val) (s : Row) : Option (List Coord) :=
  decode (c ν (mark .i s)).stop (c ν (mark .j s)).stop (c ν orderRow).stop

/-- The delivered data at `e` agree at `(ν, s)` and `(μ, t)`. -/
def sameAt (ν : Val) (s : Row) (μ : Val) (t : Row) : Coord → Bool :=
  fun e => decide ((body ν s e).datum = (body μ t e).datum)

section Laws

variable (c : Family)

/-- The cut equation at `(ν, Φ)` for a decoded list; a failed decoding fails. -/
def cutCheck (ν : Val) (Φ : Row) : Option (List Coord) → Bool
  | some L => decide (c ν Φ = cutAnswer L ν Φ)
  | none => false

/-- LP1 at one valuation. -/
def LP1At (ν : Val) : Bool := normalRows.all fun s => decide ((c ν s).stop = none)

/-- LP2 at one valuation. -/
def LP2At (ν : Val) : Bool := normalRows.all fun s => (schedule c ν s).isSome

/-- LP3 at one valuation. -/
def LP3At (ν : Val) : Bool := normalRows.all fun s => cutCheck c ν s (schedule c ν s)

/-- LP4 between two valuations: equal heads (the root view is constant), and equal tails if the
delivered datum at the common head agrees. -/
def LP4At (ν μ : Val) : Bool := normalRows.all fun s => normalRows.all fun t =>
  viewPair (sameAt ν s μ t) (schedule c ν s) (schedule c μ t)

/-- LP5 at one valuation: the literal cut at every row and every normal completion. -/
def LP5At (ν : Val) : Bool :=
  allRows.all fun Φ => (completions Φ).all fun a => cutCheck c ν Φ (schedule c ν a)

/-- LP1. -/
def LP1 : Bool := allVals.all (LP1At c)

/-- LP2. -/
def LP2 : Bool := allVals.all (LP2At c)

/-- LP3. -/
def LP3 : Bool := allVals.all (LP3At c)

/-- LP4 across every two valuations. -/
def LP4 : Bool := allVals.all fun ν => allVals.all fun μ => LP4At c ν μ

/-- LP5. -/
def LP5 : Bool := allVals.all (LP5At c)

/-- The predicate on the parity fixture. -/
def LegalProbe : Bool := LP1 c && LP2 c && LP3 c && LP4 c && LP5 c

end Laws

/-! ## The lemmas for raw candidates -/

/-- The view test on the request lists of `r` at the all-normal rows. -/
def sameIdx (s t : Row) : Coord → Bool := fun e => decide (datumIdx s e = datumIdx t e)

/-- LP4 for the request lists of `r`. It does not mention a valuation. -/
def LP4idx (r : Raw) : Bool := normalRows.all fun s => normalRows.all fun t =>
  sameView (sameIdx s t) (requested r s) (requested r t)

theorem follow_eq (ν : Val) (Φ : Row) (x : Ident) (k : Option Op) (st : State) :
    follow ν Φ x k st = cutGo ν Φ (k.toList.map (coordOf x.other)) st := by
  cases k <;> rfl

theorem enter_congr {ν : Val} {Φ : Row} {e : Coord} {st : State} {k k' : State → Answer}
    (h : (body ν Φ e).stop = none → ∀ st', k st' = k' st') :
    enter ν Φ e st k = enter ν Φ e st k' := by
  unfold enter
  cases hb : (body ν Φ e).stop with
  | none => exact h hb _
  | some t => rfl

/-- The evaluator is the literal cut of its own request list. -/
theorem run_eq_cut_self (r : Raw) (ν : Val) (Φ : Row) :
    run r ν Φ = cutAnswer (requested r Φ) ν Φ := by
  cases r <;> simp only [run, requested, cutAnswer, cutGo] <;>
    exact enter_congr fun _ st => follow_eq _ _ _ _ st

theorem iF_eq_of_completion {ν : Val} {Φ a : Row} (ha : a ∈ completions Φ)
    (h : (body ν Φ .iF).stop = none) : Φ.iF = a.iF := by
  have hag := (List.mem_filter.mp ha).2
  rw [body_stop] at h
  rcases Φ with ⟨fi, di, fj, dj⟩
  cases fi with
  | n b k => simp_all [agree, CellF.isN]
  | ab t => simp [cellTag] at h

theorem jF_eq_of_completion {ν : Val} {Φ a : Row} (ha : a ∈ completions Φ)
    (h : (body ν Φ .jF).stop = none) : Φ.jF = a.jF := by
  have hag := (List.mem_filter.mp ha).2
  rw [body_stop] at h
  rcases Φ with ⟨fi, di, fj, dj⟩
  cases fj with
  | n b => simp_all [agree, CellB.isN]
  | ab t => simp [cellTag] at h

/-- Report Lemma 3: a completion keeps the run up to the cut. -/
theorem run_eq_cutAnswer (r : Raw) (ν : Val) {Φ a : Row} (ha : a ∈ completions Φ) :
    run r ν Φ = cutAnswer (requested r a) ν Φ := by
  cases r with
  | ret => rfl
  | iF f₀ f₁ f₂ t₀ t₁ t₂ =>
    simp only [run, requested, cutAnswer, cutGo]
    refine enter_congr fun hs st => ?_
    rw [iF_eq_of_completion ha hs, follow_eq]
    rfl
  | iD k => exact run_eq_cut_self _ ν Φ
  | jF kf kt =>
    simp only [run, requested, cutAnswer, cutGo]
    refine enter_congr fun hs st => ?_
    rw [jF_eq_of_completion ha hs, follow_eq]
    rfl
  | jD k => exact run_eq_cut_self _ ν Φ

/-- The finite core of report Lemmas 1 and 2: the code tags of a raw family decode its request
list. -/
theorem decode_requested : ∀ r ∈ allRaw, ∀ s ∈ normalRows,
    decode (firstStop (mark .i s) (requested r (mark .i s)))
      (firstStop (mark .j s) (requested r (mark .j s)))
      (firstStop orderRow (requested r orderRow)) = some (requested r s) := by
  decide +kernel

/-- Report Lemmas 1 and 2: the schedule of a raw family is its request list. -/
theorem schedule_run (r : Raw) (ν : Val) {s : Row} (hs : s ∈ normalRows) :
    schedule (run r) ν s = some (requested r s) := by
  simp only [schedule, run_eq_cut_self, cutAnswer, stop_cutGo]
  exact decode_requested r (mem_allRaw r) s hs

theorem cellTag_normal : ∀ s ∈ normalRows, ∀ e ∈ coords, cellTag s e = none := by
  decide +kernel

theorem firstStop_normal {s : Row} (hs : s ∈ normalRows) : ∀ L, firstStop s L = none
  | [] => rfl
  | e :: L => by
    simp only [firstStop, cellTag_normal s hs e (mem_coords e)]
    exact firstStop_normal hs L

theorem lp1At_run (r : Raw) (ν : Val) : LP1At (run r) ν = true := by
  simp only [LP1At, List.all_eq_true, decide_eq_true_eq]
  intro s hs
  rw [run_eq_cut_self, cutAnswer, stop_cutGo, firstStop_normal hs]

theorem lp2At_run (r : Raw) (ν : Val) : LP2At (run r) ν = true := by
  simp only [LP2At, List.all_eq_true]
  intro s hs
  rw [schedule_run r ν hs]
  rfl

theorem lp3At_run (r : Raw) (ν : Val) : LP3At (run r) ν = true := by
  simp only [LP3At, List.all_eq_true]
  intro s hs
  rw [schedule_run r ν hs]
  simp only [cutCheck, decide_eq_true_eq]
  exact run_eq_cut_self r ν s

/-- The delivered data do not depend on the valuation. -/
theorem sameAt_eq (ν : Val) (s : Row) (μ : Val) (t : Row) : sameAt ν s μ t = sameIdx s t := by
  funext e
  simp only [sameAt, sameIdx, body_datum]

theorem lp4At_run (r : Raw) (ν μ : Val) : LP4At (run r) ν μ = LP4idx r := by
  rw [Bool.eq_iff_iff]
  simp only [LP4At, LP4idx, List.all_eq_true]
  refine forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun t =>
    imp_congr_right fun ht => ?_
  rw [schedule_run r ν hs, schedule_run r μ ht, sameAt_eq]
  rfl

theorem lp5At_run (r : Raw) (ν : Val) : LP5At (run r) ν = true := by
  simp only [LP5At, List.all_eq_true]
  intro Φ _ a ha
  rw [schedule_run r ν (completions_sub ha)]
  simp only [cutCheck, decide_eq_true_eq]
  exact run_eq_cutAnswer r ν ha

theorem lp1235_run (r : Raw) :
    LP1 (run r) = true ∧ LP2 (run r) = true ∧ LP3 (run r) = true ∧ LP5 (run r) = true := by
  simp only [LP1, LP2, LP3, LP5, List.all_eq_true]
  exact ⟨fun ν _ => lp1At_run r ν, fun ν _ => lp2At_run r ν, fun ν _ => lp3At_run r ν,
    fun ν _ => lp5At_run r ν⟩

theorem lp4_run (r : Raw) : LP4 (run r) = LP4idx r := by
  simp only [LP4, lp4At_run]
  cases LP4idx r <;> rfl

/-- Each raw family passes LP1, LP2, LP3 and LP5; LegalProbe is the view test on its request
lists. -/
theorem legalProbe_run (r : Raw) : LegalProbe (run r) = LP4idx r := by
  obtain ⟨h1, h2, h3, h5⟩ := lp1235_run r
  simp only [LegalProbe, h1, h2, h3, h5, lp4_run, Bool.true_and, Bool.and_true]

/-! ## Soundness and the 745-candidate completeness -/

theorem lp4idx_source : ∀ s ∈ allSources, LP4idx s.toRaw = true := by
  decide +kernel

theorem lp4idx_raw : ∀ r ∈ allRaw, LP4idx r = (r.toSource?).isSome := by
  decide +kernel

theorem toRaw_of_toSource {r : Raw} {s : Source} (h : r.toSource? = some s) : s.toRaw = r := by
  cases r with
  | iF f₀ f₁ f₂ t₀ t₁ t₂ =>
    simp only [Raw.toSource?] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      rfl
    · cases h
  | _ => cases h; rfl

/-- Soundness: every source family passes LP1 to LP5. -/
theorem legalProbe_source : ∀ s ∈ allSources, LegalProbe (run s.toRaw) = true := by
  intro s hs
  rw [legalProbe_run]
  exact lp4idx_source s hs

/-- Completeness over the 745 raw candidates: a raw candidate passes LP1 to LP5 if and only if it
has the family of an admitted source. -/
theorem legalProbe_raw_iff : ∀ r ∈ allRaw,
    LegalProbe (run r) = true ↔ ∃ s ∈ allSources, ∀ ν Φ, run r ν Φ = run s.toRaw ν Φ := by
  intro r hr
  constructor
  · intro h
    rw [legalProbe_run, lp4idx_raw r hr] at h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s, mem_allSources s, fun ν Φ => by rw [toRaw_of_toSource hs]⟩
  · rintro ⟨s, hs, he⟩
    have hc : run r = run s.toRaw := funext fun ν => funext fun Φ => he ν Φ
    rw [hc]
    exact legalProbe_source s hs

/-- 97 of the 745 raw candidates pass. -/
theorem accepted_count : (allRaw.filter fun r => LegalProbe (run r)).length = 97 := by
  simp only [legalProbe_run]
  decide +kernel

/-! ## Pins -/

/-- A base row with `i.F = (b, n)`. -/
def base (b : Bool) (k : Fin 3) : Row := ⟨.n b k, .n, .n false, .n⟩

/-- The separator row: `j.F` refuses and `j.D` diverges. -/
def sep (b : Bool) (k : Fin 3) : Row := ⟨.n b k, .n, .ab .R, .ab .V⟩

/-- The zero-only mutant: `j.F` exactly at `n = 0`, else `j.D`. -/
def zeroOnly : Raw := .iF (some .F) (some .D) (some .D) (some .F) (some .D) (some .D)

/-- The zero-only mutant passes LP1, LP2, LP3 and LP5 and fails LP4. At `n = 0` and `n = 2` with
equal `b` the delivered datum is equal and the decoded tails differ. The legal separator gives
`Refuse({a}, ε)` against `Diverge({a}, use(a)·use(a))` (report lines 487-495). -/
theorem zeroOnly_rejected :
    (LP1 (run zeroOnly) && LP2 (run zeroOnly) && LP3 (run zeroOnly) && LP5 (run zeroOnly)) = true ∧
      LegalProbe (run zeroOnly) = false ∧ LP4At (run zeroOnly) .v0 .v0 = false ∧
      datumIdx (base false 0) .iF = datumIdx (base false 2) .iF ∧
      schedule (run zeroOnly) .v0 (base false 0) = some [.iF, .jF] ∧
      schedule (run zeroOnly) .v0 (base false 2) = some [.iF, .jD] ∧
      run zeroOnly .v0 (sep false 0) = ⟨some .R, [.a], [], [], false, [], []⟩ ∧
      run zeroOnly .v0 (sep false 2) = ⟨some .V, [.a], [.use .a, .use .a], [], false, [], []⟩ := by
  obtain ⟨h1, h2, h3, h5⟩ := lp1235_run zeroOnly
  refine ⟨by simp only [h1, h2, h3, h5, Bool.and_self], ?_,
    by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  rw [legalProbe_run]
  decide +kernel

/-- The branch on `b`: `j.F` after `true`, `j.D` after `false`, for both values of `o`. -/
def bBranch : Source := .iF (some .D) (some .D) (some .F) (some .F)

/-- The branch on `b` under constant `o` is admitted (report lines 497-503). At `o = 0` the
separator gives refusal after `true` and divergence after `false`. -/
theorem bBranch_admitted : LegalProbe (run bBranch.toRaw) = true ∧
    (datumIdx (sep true 0) .iF).2 = (datumIdx (sep false 0) .iF).2 ∧
    (run bBranch.toRaw .v0 (sep true 0)).stop = some .R ∧
    (run bBranch.toRaw .v0 (sep false 0)).stop = some .V :=
  ⟨legalProbe_source _ (mem_allSources _), by decide, by decide, by decide⟩

/-- The even and odd selector: `j.F` at `o = 0`, `j.D` at `o = 1`. -/
def evenOdd : Source := .iF (some .F) (some .D) (some .F) (some .D)

/-- The even and odd selector is admitted. At `n = 0` and `n = 2` it makes the same request and
keeps distinct words; at `n = 1` it makes the other request (report lines 483-485). -/
theorem evenOdd_words : LegalProbe (run evenOdd.toRaw) = true ∧
    requested evenOdd.toRaw (base true 0) = requested evenOdd.toRaw (base true 2) ∧
    requested evenOdd.toRaw (base true 1) ≠ requested evenOdd.toRaw (base true 0) ∧
    (run evenOdd.toRaw .v0 (base true 0)).word = [] ∧
    (run evenOdd.toRaw .v0 (base true 2)).word = [.use .a, .use .a] :=
  ⟨legalProbe_source _ (mem_allSources _), by decide, by decide, by decide, by decide⟩

/-- Enter `i.F`, then `j.F` for every reply. -/
def rpos : Source := .iF (some .F) (some .F) (some .F) (some .F)

theorem rpos_exits :
    run rpos.toRaw .v2 ⟨.n false 2, .n, .ab .R, .n⟩ =
        ⟨some .R, [.a, .c], [.use .a, .use .a, .use .c], [], false, [], []⟩ ∧
      run rpos.toRaw .v2 ⟨.n false 2, .n, .ab .Q, .n⟩ =
        ⟨some .Q, [.a, .c], [.use .a, .use .a, .use .c], [], false, [], [.c]⟩ ∧
      run rpos.toRaw .v2 ⟨.n false 2, .n, .ab .V, .n⟩ =
        ⟨some .V, [.a, .c], [.use .a, .use .a, .use .c], [], false, [], []⟩ := by
  decide +kernel

/-- A failed cut equation at one row and completion fails LP5. -/
theorem lp5_false {c : Family} {ν : Val} {Φ a : Row} (hΦ : Φ ∈ allRows)
    (ha : a ∈ completions Φ) (h : cutCheck c ν Φ (schedule c ν a) = false) : LP5 c = false := by
  rw [Bool.eq_false_iff]
  intro H
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp H ν (mem_allVals ν)) Φ hΦ)
    a ha
  rw [h] at this
  exact Bool.false_ne_true this

/-- The hidden `n` of a normal `i.F` cell; 0 at an abnormal cell. -/
def nOf : CellF → Nat
  | .n _ k => k.val
  | .ab _ => 0

/-- The erasure mutant: remove `use(a)` from the word of each abnormal answer of `rpos`. -/
def eraseA (ν : Val) (Φ : Row) : Answer :=
  if (run rpos.toRaw ν Φ).stop = none then run rpos.toRaw ν Φ
  else { run rpos.toRaw ν Φ with word := (run rpos.toRaw ν Φ).word.filter (· ≠ .use .a) }

/-- The witness row at `n = 1`: `j.F` refuses. -/
def wE : Row := ⟨.n false 1, .n, .ab .R, .n⟩

/-- The completion of `wE`. -/
def wEc : Row := ⟨.n false 1, .n, .n false, .n⟩

/-- The erasure mutant passes LP1 to LP4 and fails LP5 at `v2`. The witness at `n = 1` keeps the
terminal word `use(c)` and loses `use(a)`. At every row with `n = 0` the mutant equals `rpos`
(report lines 505-517). -/
theorem erase_rejected :
    (LP1 eraseA && LP2 eraseA && LP3 eraseA && LP4 eraseA) = true ∧ LP5 eraseA = false ∧
      (eraseA .v2 wE).word = [.use .c] ∧ (run rpos.toRaw .v2 wE).word = [.use .a, .use .c] ∧
      (∀ ν ∈ allVals, ∀ Φ ∈ allRows, nOf Φ.iF = 0 → eraseA ν Φ = run rpos.toRaw ν Φ) := by
  refine ⟨by decide +kernel, lp5_false (Φ := wE) (a := wEc) (ν := .v2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The stranded-set mutant: erase the stranded set of each fault of `rpos`. -/
def strandA (ν : Val) (Φ : Row) : Answer :=
  if (run rpos.toRaw ν Φ).stop = some .Q then { run rpos.toRaw ν Φ with stranded := [] }
  else run rpos.toRaw ν Φ

/-- The stranded-set mutant fails LP5 at `v2`, where the `j.F` fault strands `c`. -/
theorem strand_rejected :
    (LP1 strandA && LP2 strandA && LP3 strandA && LP4 strandA) = true ∧ LP5 strandA = false :=
  ⟨by decide +kernel, lp5_false (Φ := ⟨.n false 0, .n, .ab .Q, .n⟩)
    (a := ⟨.n false 0, .n, .n false, .n⟩) (ν := .v2) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)⟩

/-- The tag-merge mutant: each refusal of `rpos` becomes a fault. -/
def mergeA (ν : Val) (Φ : Row) : Answer :=
  if (run rpos.toRaw ν Φ).stop = some .R then { run rpos.toRaw ν Φ with stop := some .Q }
  else run rpos.toRaw ν Φ

/-- The tag-merge mutant fails LP2: the code column of `i` reads a fault. -/
theorem merge_rejected : LP2 mergeA = false ∧ LegalProbe mergeA = false := by
  decide +kernel

/-- The cross-valuation family: `i.F; return` at `v0` and `v2`, `i.D; return` at `v1`. -/
def crossFam : Family
  | .v1, Φ => run (.iD none) .v1 Φ
  | ν, Φ => run (.iF none none none none none none) ν Φ

/-- Every clause at one valuation for a raw family. -/
theorem single_run (r : Raw) (hr : LP4idx r = true) (ν : Val) :
    (LP1At (run r) ν && LP2At (run r) ν && LP3At (run r) ν && LP4At (run r) ν ν &&
      LP5At (run r) ν) = true := by
  simp [lp1At_run, lp2At_run, lp3At_run, lp4At_run, lp5At_run, hr]

/-- The cross-valuation family passes every clause at one valuation (report lines 447-455). -/
theorem cross_single : ∀ ν ∈ allVals,
    (LP1At crossFam ν && LP2At crossFam ν && LP3At crossFam ν && LP4At crossFam ν ν &&
      LP5At crossFam ν) = true := by
  intro ν _
  cases ν
  · exact single_run (.iF none none none none none none) (by decide +kernel) .v0
  · exact single_run (.iD none) (by decide +kernel) .v1
  · exact single_run (.iF none none none none none none) (by decide +kernel) .v2

/-- The cross-valuation head equation fails: equal root views, heads `i.F` and `i.D`. -/
theorem cross_view : LP4At crossFam .v0 .v1 = false ∧ LegalProbe crossFam = false ∧
    schedule crossFam .v0 (base false 0) = some [.iF] ∧
    schedule crossFam .v1 (base false 0) = some [.iD] := by
  have h : LP4At crossFam .v0 .v1 = false := by decide +kernel
  refine ⟨h, ?_, by decide +kernel, by decide +kernel⟩
  simp [LegalProbe, LP4, allVals, h]

/-- No source has the cross-valuation family. -/
theorem cross_not_source : ¬ ∃ s ∈ allSources, ∀ ν Φ, crossFam ν Φ = run s.toRaw ν Φ := by
  rintro ⟨s, hs, he⟩
  have hc : crossFam = run s.toRaw := funext fun ν => funext fun Φ => he ν Φ
  have := legalProbe_source s hs
  rw [← hc, cross_view.2.1] at this
  exact Bool.false_ne_true this

/-- The weakened statement without LP4 is false. -/
theorem lp4_needed : ¬ ∀ c : Family, (LP1 c && LP2 c && LP3 c && LP5 c) = true →
    ∃ s ∈ allSources, ∀ ν Φ, c ν Φ = run s.toRaw ν Φ := by
  intro H
  have h := (legalProbe_raw_iff zeroOnly (mem_allRaw _)).mpr (H _ zeroOnly_rejected.1)
  rw [zeroOnly_rejected.2.1] at h
  exact Bool.false_ne_true h

/-- The weakened statement with LP4 at one valuation only is false. -/
theorem cross_needed : ¬ ∀ c : Family,
    (allVals.all fun ν => LP1At c ν && LP2At c ν && LP3At c ν && LP4At c ν ν && LP5At c ν) =
      true → ∃ s ∈ allSources, ∀ ν Φ, c ν Φ = run s.toRaw ν Φ :=
  fun H => cross_not_source (H crossFam (List.all_eq_true.mpr cross_single))

end Minerva.Affect.TrajectoryTwoPortParity

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cutAnswer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cutAnswer

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.schedule

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.LegalProbe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.LegalProbe

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.LP4idx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.LP4idx

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.mem_allVals' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.mem_allVals

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.body_stop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.body_stop

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.body_datum' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.body_datum

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.completions_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.completions_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.stop_cutGo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.stop_cutGo

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.raw_count' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.raw_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.source_count' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.source_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.allRaw_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.allRaw_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.allSources_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.allSources_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.allRows_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.allRows_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.normalRows_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.normalRows_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.mem_allRaw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.mem_allRaw

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.mem_allSources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.mem_allSources

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.follow_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.follow_eq

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.enter_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.enter_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.run_eq_cut_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.run_eq_cut_self

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.iF_eq_of_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.iF_eq_of_completion

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.jF_eq_of_completion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.jF_eq_of_completion

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.run_eq_cutAnswer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.run_eq_cutAnswer

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.decode_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.decode_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.schedule_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.schedule_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cellTag_normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cellTag_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.firstStop_normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.firstStop_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp1At_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp1At_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp2At_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp2At_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp3At_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp3At_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.sameAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.sameAt_eq

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp4At_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp4At_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp5At_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp5At_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp1235_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp1235_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp4_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp4_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.legalProbe_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.legalProbe_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp4idx_source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp4idx_source

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp4idx_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp4idx_raw

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.toRaw_of_toSource' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.toRaw_of_toSource

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.legalProbe_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.legalProbe_source

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.legalProbe_raw_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.legalProbe_raw_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.accepted_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.accepted_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.zeroOnly_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.zeroOnly_rejected

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.bBranch_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.bBranch_admitted

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.evenOdd_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.evenOdd_words

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.rpos_exits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.rpos_exits

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp5_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp5_false

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.erase_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.erase_rejected

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.strand_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.strand_rejected

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.merge_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.merge_rejected

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.single_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.single_run

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cross_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cross_single

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cross_view' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cross_view

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cross_not_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cross_not_source

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.lp4_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.lp4_needed

/-- info: 'Minerva.Affect.TrajectoryTwoPortParity.cross_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortParity.cross_needed

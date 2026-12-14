import Minerva.Affect.TrajectoryTwoPortCode

/-!
# Diagnostic symbols and the completion-free relation at the two-entry corner

This module makes the owner-code predicate of `Minerva.Affect.TrajectoryTwoPortCode` parametric
in its diagnostic symbols. It pins the one-tag collapse
(report lines 118-122 and 518-526) and states the completion-free answer relation CF (report
lines 296-378). All statements are at the 400-row corner.

* `Symbols`: a code pair (`codeF`, `codeD`) and a separate order pair (`ordI`, `ordJ`). Each pair
  has two distinct abnormal tags. `markS`, `orderRowS` and `scheduleS` are the marker, the order
  row and the decoder for these symbols. A tag outside the code pair, or outside the order pair at
  the order row, fails. `LPOf c sch` is LP1 to LP5 for a schedule table `sch`, with the cut
  `cutExit`. `LegalProbeS σ c` (TP1 to TP5) is `LPOf` for `scheduleS σ c`.
* `legalProbeS_RV_eq`: the symbols `R`, `V` give `LegalProbe`. `legalProbeS_sound`: for each `σ`
  the 25 tree families pass (`scheduleT_requested`). `legalProbeS_corner_iff`: for each `σ` and
  each family, the test holds if and only if one tree realizes the family. There is no finiteness
  hypothesis on the family. The proof repeats the N1 construction for a schedule table
  (`tab_eq_requested`, `forget_treeOfTab`); it does not use the tag symmetry C3.
  `rq_corner_iff`: the refusal/fault instance. `ternary_corner_iff`: the code `R`, `Q` with the
  order pair `V`, `R`. `legalProbeS_indep`: all choices select the same 25 families.
* `oneTag_collapse` (report Theorem O1): on the 36 rows whose abnormal answers are all `R`
  (`rowsR`), the trees `i.D; j.D` and `j.D; i.D` have one family. `oneTag_distinct_count`: 24
  distinct families on `rowsR`. `full_distinct_count`: 25 on `allInterps`.
  `oneTag_collapse_fails_full`: the two D/D families differ on `allInterps`.
* `rel F c`: CF on a finite sample `F` (report lines 319-332). The root-return alternative holds,
  or one first request `e` forwards at each row abnormal at `e` and has one common second option
  (`compat`) for each delivered datum. `CF B c`: `rel` holds on each sample of at most `B` rows.
  `cf_of_tree`, `cf_sound`, `cf_sound_lit`: each tree family passes at each bound.
  `tree_of_rel`: a global alternative gives a tree.
* `finite_witness` (report line 348): sets without a common element of a list `U` have at most
  `U.length` members without a common element. `rel_witness`: if no alternative is global, at most
  13 rows refute `rel`. `cf_corner_iff`: CF at the bound 13 holds if and only if one tree
  realizes the family (report lines 353-360). `rel_witness_lit` and `cf_lit_corner_iff`: the same
  at the bound 8, from the visible reply-list lengths (`root_ne_cut`, `stop_ne_request`, report
  lines 366-378).
* Pins. `bad_profileS`: the W family passes TP1 to TP4 for `R`, `Q` and fails TP5.
  `swapCode_unsound` and `swapOrder_unsound`: a decoder that exchanges the code symbols or the
  order symbols rejects the family of `exTree`. `cf_one_admits_bad`: CF at the bound 1 accepts the
  W family, which no tree realizes. `bad_two_rows`: two rows refute it.
* Exact arity. `RealOn F c`: one tree agrees with `c` on each row of `F`. `rel_real`:
  `rel F c` holds if and only if `RealOn F c`, for each finite sample. `cf_three_corner_iff`: CF
  at the bound 3 holds if and only if one tree realizes the family. Two anchor rows fix the tree
  (`anchor_separates`), and a third row reads each value. `cf_two_admits_peek`: the two peek
  families `collapsed` (`i.D` first) and its mirror `collapsedJ` (`j.D` first) meet CF at the
  bound 2, and no tree realizes them; the rows `(T, u, T, u)`, `(T, u, T, R)`, `(T, R, T, u)`
  refute both (`peek_three_rows`). `cf_exact_arity`: 3 is the least bound.
* The six-row core. `corner_core6`: the rows `core6` with the labels `coreLabel` (five
  refusals and one fault) have no realizer, and each deletion of one row has one
  (`core6_witness` names the six trees). `core6_arity_five`: on the legal subdomain `core6` the
  relation holds on each sample of at most five rows and fails on all six. So a row-local law
  complete on this subdomain reads at least six rows.
* The hereditary cap. `headAlt_witness_lit_on` and `rel_witness_lit_on`: the bound 8 of
  `rel_witness_lit` holds on each row list `U`, with the witness rows inside `U`.
  `core_length_le_eight`: a list of distinct rows that no tree realizes, with each deletion of
  one row realizable, has at most 8 rows. So each core at the corner has at most 8 rows.

Non-claims. Empty captures and empty residual packets only: there is no capture model (that is
`Minerva.Affect.TrajectoryTwoPortCapture`, which this module does not import), no declared
observation, no arguments, no legality relation (each row of `allInterps` is legal), one root
class and no composition. The bounds 8 and 13 are sufficient; the least bound is 3
(`cf_exact_arity`). CF reads the bare `Exit`: an abnormal exit carries no prefix. For an answer
that keeps the prefix at an abnormal exit the least bound is 2 ( report line 202, evidence
only); this module does not mechanize that answer. The tests are extensional predicates on
families; they are not judgments on `Cmd`.
-/

namespace Minerva.Affect.TrajectoryTwoPortSymbols

open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortRelation
open Minerva.Affect.TrajectoryTwoPortRelationComplete
open Minerva.Affect.TrajectoryTwoPortCut
open Minerva.Affect.TrajectoryTwoPortCode

/-! ## Diagnostic symbols -/

/-- The three abnormal tags. -/
def tags : List Tag := [.V, .Q, .R]

theorem mem_tags (t : Tag) : t ∈ tags := by
  cases t <;> decide

/-- Diagnostic symbols: a code pair for the two operations of one owner, and an order pair for
the two owners. Each pair has two distinct tags (report lines 215-221). -/
structure Symbols where
  codeF : Tag
  codeD : Tag
  ordI : Tag
  ordJ : Tag
  code_ne : codeF ≠ codeD
  ord_ne : ordI ≠ ordJ

/-- One pair for the code and the order. -/
def Symbols.binary (a b : Tag) (h : a ≠ b) : Symbols := ⟨a, b, a, b, h, h⟩

/-- The N1 symbols: refusal and divergence. -/
def symRV : Symbols := .binary .R .V (by decide)

/-- The store symbols: refusal and fault. -/
def symRQ : Symbols := .binary .R .Q (by decide)

/-- A ternary configuration: the code `R`, `Q` and the order pair `V`, `R`. -/
def symTernary : Symbols := ⟨.R, .Q, .V, .R, by decide, by decide⟩

/-- The marker for the code pair (`a`, `b`): owner `x` answers `a` at `x.F` and `b` at `x.D`;
the other owner keeps its answers in `s`. -/
def markT (a b : Tag) : Ident → Interp → Interp
  | .i, s => { s with iF := AnsF.ofTag a, iD := AnsD.ofTag b }
  | .j, s => { s with jF := AnsF.ofTag a, jD := AnsD.ofTag b }

/-- The order row for the pair (`p`, `q`): each `i` coordinate answers `p`, each `j` coordinate
answers `q`. -/
def orderT (p q : Tag) : Interp := ⟨AnsF.ofTag p, AnsD.ofTag p, AnsF.ofTag q, AnsD.ofTag q⟩

/-- One code column: normal is unused, `a` is `x.F`, `b` is `x.D`, another tag fails. -/
def decodeOwnerT (a b : Tag) (x : Ident) : Option Tag → Option (Option Coord)
  | none => some none
  | some t => if t = a then some (some (coordOf x .F))
    else if t = b then some (some (coordOf x .D)) else none

/-- The decoder for the code pair (`a`, `b`) and the order pair (`p`, `q`). If both owners are
used, `p` puts the `i` request first and `q` puts the `j` request first. -/
def decodeT (a b p q : Tag) (ti tj tk : Option Tag) : Option (List Coord) :=
  match decodeOwnerT a b .i ti, decodeOwnerT a b .j tj with
  | some none, some none => some []
  | some (some e), some none => some [e]
  | some none, some (some f) => some [f]
  | some (some e), some (some f) =>
    if tk = some p then some [e, f] else if tk = some q then some [f, e] else none
  | _, _ => none

/-- The decoded request list at the all-normal row `s` for the four tags. -/
def scheduleT (a b p q : Tag) (c : Interp → Exit) (s : Interp) : Option (List Coord) :=
  decodeT a b p q (exitTag (c (markT a b .i s))) (exitTag (c (markT a b .j s)))
    (exitTag (c (orderT p q)))

/-- The marker of `σ`. -/
def markS (σ : Symbols) : Ident → Interp → Interp := markT σ.codeF σ.codeD

/-- The order row of `σ`. -/
def orderRowS (σ : Symbols) : Interp := orderT σ.ordI σ.ordJ

/-- The decoded request list of `c` at `s` for `σ`. -/
def scheduleS (σ : Symbols) (c : Interp → Exit) (s : Interp) : Option (List Coord) :=
  decodeT σ.codeF σ.codeD σ.ordI σ.ordJ (exitTag (c (markS σ .i s))) (exitTag (c (markS σ .j s)))
    (exitTag (c (orderRowS σ)))

/-- LP1 to LP5 for a schedule table `sch`; the cut is `cutExit`. -/
def LPOf (c : Interp → Exit) (sch : Interp → Option (List Coord)) : Bool :=
  LP1 c && normalRows.all (fun s => (sch s).isSome) &&
    normalRows.all (fun s => cutCheck c s (sch s)) && views sch &&
    allInterps.all fun Φ => (completions Φ).all fun a => cutCheck c Φ (sch a)

/-- TP1 to TP5 (report lines 225-241) for the symbols `σ`. -/
def LegalProbeS (σ : Symbols) (c : Interp → Exit) : Bool := LPOf c (scheduleS σ c)

/-- The public family of a tree. -/
def treeFam (t : Tree) (Φ : Interp) : Exit := forget (eval t Φ)

/-! ## The N1 instance -/

/-- The symbols `R`, `V` give the N1 schedule. -/
theorem scheduleS_RV : scheduleS symRV = schedule := by
  have hm : markT .R .V = mark := by
    funext x s
    cases x <;> rfl
  have hd : decodeT .R .V .R .V = decode := by
    funext ti tj tk
    rcases ti with _ | _ | _ | _ <;> rcases tj with _ | _ | _ | _ <;>
      rcases tk with _ | _ | _ | _ <;> rfl
  funext c s
  simp only [scheduleS, markS, orderRowS, symRV, Symbols.binary, hm, hd]
  rfl

/-- The symbols `R`, `V` give the N1 predicate. -/
theorem legalProbeS_RV_eq : LegalProbeS symRV = LegalProbe := by
  funext c
  rw [LegalProbeS, scheduleS_RV]
  rfl

/-! ## Soundness -/

theorem all_congr_mem {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- LP1 to LP5 read a schedule table only at the all-normal rows. -/
theorem LPOf_congr (c : Interp → Exit) {sch sch' : Interp → Option (List Coord)}
    (h : ∀ s ∈ normalRows, sch s = sch' s) : LPOf c sch = LPOf c sch' := by
  simp only [LPOf]
  rw [all_congr_mem fun s hs => congrArg Option.isSome (h s hs),
    all_congr_mem fun s hs => congrArg (cutCheck c s) (h s hs), views_congr h,
    all_congr_mem fun Φ _ => all_congr_mem fun a ha => congrArg (cutCheck c Φ) (h a (completions_sub ha))]

/-- For distinct code tags and distinct order tags, the schedule of a tree family is its request
list. -/
theorem scheduleT_requested : ∀ a ∈ tags, ∀ b ∈ tags, ∀ p ∈ tags, ∀ q ∈ tags, a ≠ b → p ≠ q →
    ∀ t ∈ allTrees, ∀ s ∈ normalRows, scheduleT a b p q (treeFam t) s = some (requested t s) := by
  decide +kernel

theorem scheduleS_requested (σ : Symbols) (t : Tree) :
    ∀ s ∈ normalRows, scheduleS σ (treeFam t) s = some (requested t s) :=
  scheduleT_requested _ (mem_tags _) _ (mem_tags _) _ (mem_tags _) _ (mem_tags _) σ.code_ne
    σ.ord_ne t (mem_allTrees t)

/-- Theorem TP at the corner, soundness: every tree family passes for every `σ`. -/
theorem legalProbeS_sound (σ : Symbols) (t : Tree) : LegalProbeS σ (treeFam t) = true := by
  rw [LegalProbeS, LPOf_congr _ fun s hs => (scheduleS_requested σ t s hs).trans
    (schedule_requested t (mem_allTrees t) s hs).symm]
  exact legalProbe_sound t (mem_allTrees t)

/-! ## Completeness -/

/-- Each decoded list is in `schedVals`. -/
theorem decodeT_mem : ∀ a ∈ tags, ∀ b ∈ tags, ∀ p ∈ tags, ∀ q ∈ tags,
    ∀ ti ∈ tagVals, ∀ tj ∈ tagVals, ∀ tk ∈ tagVals,
      inSchedVals (decodeT a b p q ti tj tk) = true := by
  decide +kernel

theorem scheduleS_mem {σ : Symbols} {c : Interp → Exit} {s : Interp} {L : List Coord}
    (h : scheduleS σ c s = some L) : L ∈ schedVals := by
  have hm := decodeT_mem _ (mem_tags σ.codeF) _ (mem_tags σ.codeD) _ (mem_tags σ.ordI) _
    (mem_tags σ.ordJ) _ (mem_tagVals (exitTag (c (markS σ .i s)))) _
    (mem_tagVals (exitTag (c (markS σ .j s)))) _ (mem_tagVals (exitTag (c (orderRowS σ))))
  rw [show decodeT _ _ _ _ _ _ _ = scheduleS σ c s from rfl, h] at hm
  simpa [inSchedVals] using hm

/-- The tree that a schedule table at the four all-normal rows gives. -/
def treeOfTab (sch : Interp → Option (List Coord)) : Tree :=
  treeOf4 ((sch (nrow true true)).getD []) ((sch (nrow true false)).getD [])
    ((sch (nrow false true)).getD []) ((sch (nrow false false)).getD [])

theorem some_of_all {sch : Interp → Option (List Coord)}
    (h : normalRows.all (fun s => (sch s).isSome) = true) (b₁ b₂ : Bool) :
    ∃ L, sch (nrow b₁ b₂) = some L :=
  Option.isSome_iff_exists.mp (List.all_eq_true.mp h _ (nrow_mem b₁ b₂))

/-- A schedule table with values in `schedVals` that meets the decoder and view clauses is the
request table of `treeOfTab`. -/
theorem tab_eq_requested {sch : Interp → Option (List Coord)}
    (hmem : ∀ s L, sch s = some L → L ∈ schedVals)
    (h2 : normalRows.all (fun s => (sch s).isSome) = true) (h4 : views sch = true) :
    ∀ s ∈ normalRows, sch s = some (requested (treeOfTab sch) s) := by
  obtain ⟨a, ha⟩ := some_of_all h2 true true
  obtain ⟨b, hb⟩ := some_of_all h2 true false
  obtain ⟨d, hd⟩ := some_of_all h2 false true
  obtain ⟨e, he⟩ := some_of_all h2 false false
  have hagree : ∀ s ∈ normalRows, sch s = tup a b d e s := by
    rw [normalRows_eq]
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
    · exact he
  have hv : views (tup a b d e) = true := by
    rw [← views_congr hagree]
    exact h4
  have ht : treeOfTab sch = treeOf4 a b d e := by
    simp only [treeOfTab, ha, hb, hd, he, Option.getD_some]
  intro s hs
  rw [hagree s hs, ht]
  exact tree_of_views a (hmem _ _ ha) b (hmem _ _ hb) d (hmem _ _ hd) e (hmem _ _ he) hv s hs

/-- Completeness for a schedule table: LP1 to LP5 give the family of `treeOfTab`. -/
theorem forget_treeOfTab {c : Interp → Exit} {sch : Interp → Option (List Coord)}
    (hmem : ∀ s L, sch s = some L → L ∈ schedVals) (h : LPOf c sch = true) (Φ : Interp) :
    c Φ = treeFam (treeOfTab sch) Φ := by
  simp only [LPOf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, h2⟩, _⟩, h4⟩, h5⟩ := h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (completions_ne Φ (mem_allInterps Φ))
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h5 Φ (mem_allInterps Φ)) a ha
  rw [tab_eq_requested hmem h2 h4 a (completions_sub ha)] at hc
  simp only [cutCheck, decide_eq_true_eq] at hc
  rw [hc, treeFam, forget_eval_eq_cutExit _ (mem_allTrees _) Φ (mem_allInterps Φ) a ha]

/-- Theorem TP at the corner: for every choice of symbols and every family, the test holds if
and only if one tree realizes the family. There is no finiteness hypothesis on `c`. -/
theorem legalProbeS_corner_iff (σ : Symbols) (c : Interp → Exit) :
    LegalProbeS σ c = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · intro h
    exact ⟨_, forget_treeOfTab (fun _ _ => scheduleS_mem) h⟩
  · rintro ⟨t, ht⟩
    have hc : c = treeFam t := funext ht
    rw [hc]
    exact legalProbeS_sound σ t

/-- The refusal/fault instance (the store alphabet). -/
theorem rq_corner_iff (c : Interp → Exit) :
    LegalProbeS symRQ c = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) :=
  legalProbeS_corner_iff symRQ c

/-- The ternary instance: the code `R`, `Q` and the order pair `V`, `R`. -/
theorem ternary_corner_iff (c : Interp → Exit) :
    LegalProbeS symTernary c = true ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) :=
  legalProbeS_corner_iff symTernary c

/-- All choices of symbols select the same families: the 25 tree families. -/
theorem legalProbeS_indep (σ σ' : Symbols) (c : Interp → Exit) :
    LegalProbeS σ c = LegalProbeS σ' c := by
  rw [Bool.eq_iff_iff, legalProbeS_corner_iff, legalProbeS_corner_iff]

/-! ## The one-tag collapse -/

/-- The rows whose abnormal answers are all refusals. -/
def rowsR : List Interp :=
  allInterps.filter fun Φ => [Φ.iF.toAns, Φ.iD.toAns, Φ.jF.toAns, Φ.jD.toAns].all fun a =>
    a != .fault && a != .diverge

theorem rowsR_length : rowsR.length = 36 := by
  decide +kernel

/-- Report Theorem O1 at the corner: with the alphabet `R` alone, `i.D; j.D` and `j.D; i.D` have
one family. -/
theorem oneTag_collapse : ∀ Φ ∈ rowsR,
    forget (eval (.enterD .i (some .D)) Φ) = forget (eval (.enterD .j (some .D)) Φ) := by
  decide +kernel

/-- The family of a tree on a list of rows. -/
def famOn (rows : List Interp) (t : Tree) : List Exit := rows.map (treeFam t)

/-- 24 distinct families on the rows with refusal only (report line 570). -/
theorem oneTag_distinct_count : ((allTrees.map (famOn rowsR)).dedup).length = 24 := by
  decide +kernel

/-- 25 distinct families on `allInterps`. -/
theorem full_distinct_count : ((allTrees.map (famOn allInterps)).dedup).length = 25 := by
  decide +kernel

/-- On `allInterps` the two D/D trees have different families. -/
theorem oneTag_collapse_fails_full : ¬ ∀ Φ ∈ allInterps,
    forget (eval (.enterD .i (some .D)) Φ) = forget (eval (.enterD .j (some .D)) Φ) := by
  decide +kernel

/-! ## Pins for the symbols -/

/-- The W family passes TP1 to TP4 for `R`, `Q` and fails TP5. -/
theorem bad_profileS : LegalProbeS symRQ badExit = false ∧
    (LP1 badExit && normalRows.all (fun s => (scheduleS symRQ badExit s).isSome) &&
      normalRows.all (fun s => cutCheck badExit s (scheduleS symRQ badExit s)) &&
      views (scheduleS symRQ badExit)) = true := by
  decide +kernel

/-- A mutant decoder that reads the code pair `R`, `Q` in exchanged order. -/
def swapCodeSchedule (c : Interp → Exit) (s : Interp) : Option (List Coord) :=
  decodeT .Q .R .R .Q (exitTag (c (markT .R .Q .i s))) (exitTag (c (markT .R .Q .j s)))
    (exitTag (c (orderT .R .Q)))

/-- A mutant decoder that reads the order pair `R`, `Q` in exchanged order. -/
def swapOrderSchedule (c : Interp → Exit) (s : Interp) : Option (List Coord) :=
  decodeT .R .Q .Q .R (exitTag (c (markT .R .Q .i s))) (exitTag (c (markT .R .Q .j s)))
    (exitTag (c (orderT .R .Q)))

/-- The code-exchange mutant rejects the family of `exTree`; so soundness fails for it. -/
theorem swapCode_unsound : LPOf (treeFam exTree) (swapCodeSchedule (treeFam exTree)) = false := by
  decide +kernel

/-- The order-exchange mutant rejects the family of `exTree`. -/
theorem swapOrder_unsound :
    LPOf (treeFam exTree) (swapOrderSchedule (treeFam exTree)) = false := by
  decide +kernel

/-! ## The completion-free relation -/

/-- The second options after a first request at `e`: stop, or one coordinate of the other
owner. -/
def tailOpts : Coord → List (Option Coord)
  | .iF => [none, some .jF, some .jD]
  | .iD => [none, some .jF, some .jD]
  | .jF => [none, some .iF, some .iD]
  | .jD => [none, some .iF, some .iD]

/-- The option `f` after `e` is compatible with the row `z`: `c z` is the literal cut of
`e` and `f` at `z` (report lines 310-312). -/
def compat (c : Interp → Exit) (z : Interp) (e : Coord) (f : Option Coord) : Bool :=
  decide (c z = cutExit (e :: f.toList) z)

/-- The root-return alternative on the sample `F`. -/
def rootAlt (F : List Interp) (c : Interp → Exit) : Bool :=
  F.all fun z => decide (c z = cutExit [] z)

/-- The first-request alternative `e` on the sample `F`: forwarding at each row abnormal at `e`,
and for each delivered datum `d` one option compatible with each row of the sample whose answer
at `e` is the normal reply `d`. -/
def headAlt (F : List Interp) (c : Interp → Exit) (e : Coord) : Bool :=
  F.all (fun z => normalAt z e || decide (c z = cutExit [e] z)) &&
    reps.all fun d => (tailOpts e).any fun f =>
      F.all fun z => !decide (ansAt z e = .normal d) || compat c z e f

/-- The CF relation on a finite sample (report lines 319-332). It does not mention `Tree`,
`eval`, a completion or a marker. -/
def rel (F : List Interp) (c : Interp → Exit) : Bool := rootAlt F c || coords.any (headAlt F c)

/-- CF at the bound `B`: the relation holds on every sample of at most `B` rows. Each row of
`allInterps` is legal, and the corner has one root class. -/
def CF (B : Nat) (c : Interp → Exit) : Prop := ∀ F : List Interp, F.length ≤ B → rel F c = true

theorem all_of_sub {α : Type} {l l' : List α} {p : α → Bool} (hs : ∀ x ∈ l', x ∈ l)
    (h : l.all p = true) : l'.all p = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (hs x hx)

theorem rootAlt_sub {F G : List Interp} {c : Interp → Exit} (hs : ∀ z ∈ G, z ∈ F)
    (h : rootAlt F c = true) : rootAlt G c = true :=
  all_of_sub hs h

theorem headAlt_sub {F G : List Interp} {c : Interp → Exit} {e : Coord} (hs : ∀ z ∈ G, z ∈ F)
    (h : headAlt F c e = true) : headAlt G c e = true := by
  simp only [headAlt, Bool.and_eq_true] at h ⊢
  refine ⟨all_of_sub hs h.1, List.all_eq_true.mpr fun d hd => ?_⟩
  obtain ⟨f, hf, hF⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 d hd)
  exact List.any_eq_true.mpr ⟨f, hf, all_of_sub hs hF⟩

/-- The relation is closed under subsamples. -/
theorem rel_sub {F G : List Interp} {c : Interp → Exit} (hs : ∀ z ∈ G, z ∈ F)
    (h : rel F c = true) : rel G c = true := by
  simp only [rel, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with h | ⟨e, he, h⟩
  · exact Or.inl (rootAlt_sub hs h)
  · exact Or.inr ⟨e, he, headAlt_sub hs h⟩

/-- Every tree family meets the relation on all rows. -/
theorem rel_tree : ∀ t ∈ allTrees, rel allInterps (treeFam t) = true := by
  decide +kernel

/-- Report Theorem CF, soundness: each tree family meets CF at each bound. -/
theorem cf_of_tree (B : Nat) (t : Tree) : CF B (treeFam t) :=
  fun _ _ => rel_sub (fun z _ => mem_allInterps z) (rel_tree t (mem_allTrees t))

theorem cf_sound : ∀ t ∈ allTrees, CF 13 (treeFam t) := fun t _ => cf_of_tree 13 t

theorem cf_sound_lit : ∀ t ∈ allTrees, CF 8 (treeFam t) := fun t _ => cf_of_tree 8 t

/-! ## A global alternative gives a tree -/

/-- The tree with first request `e` and the options `gt`, `gf` after a force reply and `gu`
after a discard reply. -/
def pickTree (e : Coord) (gt gf gu : Option Coord) : Tree :=
  match e with
  | .iF => .enterF .i (gt.map Coord.op) (gf.map Coord.op)
  | .jF => .enterF .j (gt.map Coord.op) (gf.map Coord.op)
  | .iD => .enterD .i (gu.map Coord.op)
  | .jD => .enterD .j (gu.map Coord.op)

/-- The option for a delivered datum. -/
def pickOpt (gt gf gu : Option Coord) : Rep → Option Coord
  | .bool true => gt
  | .bool false => gf
  | .unit => gu

/-- The literal request list of `pickTree` at `Φ`. -/
def pickList (e : Coord) (g : Rep → Option Coord) (Φ : Interp) : List Coord :=
  match ansAt Φ e with
  | .normal d => e :: (g d).toList
  | _ => [e]

theorem pickTree_eval : ∀ e ∈ coords, ∀ gt ∈ tailOpts e, ∀ gf ∈ tailOpts e, ∀ gu ∈ tailOpts e,
    ∀ Φ ∈ allInterps,
      forget (eval (pickTree e gt gf gu) Φ) = cutExit (pickList e (pickOpt gt gf gu) Φ) Φ := by
  decide +kernel

/-- A global alternative of the relation gives a tree (report lines 358-360). -/
theorem tree_of_rel {c : Interp → Exit} (h : rel allInterps c = true) :
    ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  simp only [rel, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨e, he, h⟩
  · refine ⟨.ret, fun Φ => ?_⟩
    have := List.all_eq_true.mp h Φ (mem_allInterps Φ)
    rw [decide_eq_true_eq] at this
    rw [this]
    rfl
  · simp only [headAlt, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have opt : ∀ d, ∃ f ∈ tailOpts e, ∀ z, ansAt z e = .normal d → compat c z e f = true := by
      intro d
      obtain ⟨f, hf, hF⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d (mem_reps d))
      refine ⟨f, hf, fun z hz => ?_⟩
      have := List.all_eq_true.mp hF z (mem_allInterps z)
      simpa [hz] using this
    obtain ⟨gt, hgt, Ht⟩ := opt (.bool true)
    obtain ⟨gf, hgf, Hf⟩ := opt (.bool false)
    obtain ⟨gu, hgu, Hu⟩ := opt .unit
    refine ⟨pickTree e gt gf gu, fun Φ => ?_⟩
    rw [pickTree_eval e he gt hgt gf hgf gu hgu Φ (mem_allInterps Φ)]
    have hΦ := List.all_eq_true.mp h1 Φ (mem_allInterps Φ)
    cases ha : ansAt Φ e with
    | normal d =>
      have key : compat c Φ e (pickOpt gt gf gu d) = true := by
        rcases d with (_ | _) | _
        · exact Hf Φ ha
        · exact Ht Φ ha
        · exact Hu Φ ha
      simp only [compat, decide_eq_true_eq] at key
      simp only [pickList, ha]
      exact key
    | refuse | fault | diverge =>
      simp only [normalAt, ha, Bool.false_or, decide_eq_true_eq] at hΦ
      simp only [pickList, ha]
      exact hΦ

/-! ## The finite witness lemma and completeness -/

/-- Report line 348: if the sets `P i` (`i` in any index type) have no common element of the
finite list `U`, then at most `U.length` of them have no common element of `U`. -/
theorem finite_witness {α ι : Type} (U : List α) (P : ι → α → Bool)
    (h : ∀ u ∈ U, ∃ i, P i u = false) :
    ∃ I : List ι, I.length ≤ U.length ∧ ∀ u ∈ U, ∃ i ∈ I, P i u = false := by
  induction U with
  | nil => exact ⟨[], le_refl _, fun u hu => absurd hu (List.not_mem_nil)⟩
  | cons u U ih =>
    obtain ⟨i, hi⟩ := h u (List.mem_cons_self ..)
    obtain ⟨I, hl, hI⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    refine ⟨i :: I, by simp [hl], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, List.mem_cons_self .., hi⟩
    · obtain ⟨j, hj, hj'⟩ := hI v hv
      exact ⟨j, List.mem_cons_of_mem _ hj, hj'⟩

theorem not_all {α : Type} {l : List α} {p : α → Bool} (h : l.all p = false) :
    ∃ x ∈ l, p x = false := by
  induction l with
  | nil => exact absurd h (fun h' => Bool.noConfusion h')
  | cons x l ih =>
    cases hx : p x with
    | false => exact ⟨x, List.mem_cons_self .., hx⟩
    | true =>
      simp only [List.all_cons, hx, Bool.true_and] at h
      obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-- A failed root alternative has a witness of one row. -/
theorem rootAlt_witness {c : Interp → Exit} (h : rootAlt allInterps c = false) :
    ∃ W : List Interp, W.length ≤ 1 ∧ rootAlt W c = false := by
  obtain ⟨z, -, hz⟩ := not_all h
  exact ⟨[z], le_refl _, by simp [rootAlt] at hz ⊢; exact hz⟩

/-- A datum group in which each option fails at some row refutes the alternative `e`. -/
theorem headAlt_false_of_group {W : List Interp} {c : Interp → Exit} {e : Coord} (d : Rep)
    (hW : ∀ f ∈ tailOpts e, ∃ z ∈ W, (!decide (ansAt z e = .normal d) || compat c z e f) = false) :
    headAlt W c e = false := by
  simp only [headAlt, Bool.and_eq_false_iff]
  right
  refine Bool.eq_false_iff.mpr fun hh => ?_
  obtain ⟨f, hf, hF⟩ := List.any_eq_true.mp (List.all_eq_true.mp hh d (mem_reps d))
  obtain ⟨z, hz, hz'⟩ := hW f hf
  rw [List.all_eq_true.mp hF z hz] at hz'
  exact absurd hz' (by decide)

/-- A failed first-request alternative has a witness of at most three rows. -/
theorem headAlt_witness {c : Interp → Exit} {e : Coord} (h : headAlt allInterps c e = false) :
    ∃ W : List Interp, W.length ≤ 3 ∧ headAlt W c e = false := by
  cases h1 : allInterps.all (fun z => normalAt z e || decide (c z = cutExit [e] z)) with
  | false =>
    obtain ⟨z, -, hz⟩ := not_all h1
    refine ⟨[z], by simp, ?_⟩
    simp only [headAlt, List.all_cons, List.all_nil, hz, Bool.and_true, Bool.false_and]
  | true =>
    simp only [headAlt, h1, Bool.true_and] at h
    obtain ⟨d, -, hd⟩ := not_all h
    have hex : ∀ f ∈ tailOpts e, ∃ z : Interp,
        (!decide (ansAt z e = .normal d) || compat c z e f) = false := by
      intro f hf
      have : (allInterps.all fun z => !decide (ansAt z e = .normal d) || compat c z e f) = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hd f hf)
      obtain ⟨z, -, hz⟩ := not_all this
      exact ⟨z, hz⟩
    obtain ⟨W, hl, hW⟩ := finite_witness (tailOpts e)
      (fun z f => !decide (ansAt z e = .normal d) || compat c z e f) hex
    replace hl : W.length ≤ 3 := by cases e <;> exact hl
    exact ⟨W, hl, headAlt_false_of_group d hW⟩

theorem rootAlt_false_sup {F G : List Interp} {c : Interp → Exit} (hs : ∀ z ∈ F, z ∈ G)
    (h : rootAlt F c = false) : rootAlt G c = false := by
  cases hh : rootAlt G c
  · rfl
  · rw [rootAlt_sub hs hh] at h
    exact absurd h (by decide)

theorem headAlt_false_sup {F G : List Interp} {c : Interp → Exit} {e : Coord}
    (hs : ∀ z ∈ F, z ∈ G) (h : headAlt F c e = false) : headAlt G c e = false := by
  cases hh : headAlt G c e
  · rfl
  · rw [headAlt_sub hs hh] at h
    exact absurd h (by decide)

/-- The relation from failed alternatives on subsamples. -/
theorem rel_false_of {W : List Interp} {c : Interp → Exit} (hr : rootAlt W c = false)
    (hh : ∀ e ∈ coords, headAlt W c e = false) : rel W c = false := by
  simp only [rel, hr, Bool.false_or]
  cases h : coords.any (headAlt W c)
  · rfl
  · obtain ⟨e, he, h'⟩ := List.any_eq_true.mp h
    rw [hh e he] at h'
    exact absurd h' Bool.false_ne_true

/-- If no alternative is global, a sample of at most 13 rows refutes the relation (report line
353: `1 + n_i (n_j + 1) + n_j (n_i + 1)` with `n_i = n_j = 2`). -/
theorem rel_witness {c : Interp → Exit} (h : rel allInterps c = false) :
    ∃ W : List Interp, W.length ≤ 13 ∧ rel W c = false := by
  simp only [rel, Bool.or_eq_false_iff] at h
  obtain ⟨hr, hh⟩ := h
  have hhe : ∀ e ∈ coords, headAlt allInterps c e = false := by
    intro e he
    cases h' : headAlt allInterps c e
    · rfl
    · have := List.any_eq_true.mpr ⟨e, he, h'⟩
      rw [hh] at this
      exact absurd this Bool.false_ne_true
  obtain ⟨W₀, l₀, h₀⟩ := rootAlt_witness hr
  obtain ⟨W₁, l₁, h₁⟩ := headAlt_witness (hhe .iF (by decide))
  obtain ⟨W₂, l₂, h₂⟩ := headAlt_witness (hhe .iD (by decide))
  obtain ⟨W₃, l₃, h₃⟩ := headAlt_witness (hhe .jF (by decide))
  obtain ⟨W₄, l₄, h₄⟩ := headAlt_witness (hhe .jD (by decide))
  refine ⟨W₀ ++ W₁ ++ W₂ ++ W₃ ++ W₄, by simp only [List.length_append]; omega, ?_⟩
  refine rel_false_of (rootAlt_false_sup (fun z hz => by simp [hz]) h₀) ?_
  intro e he
  simp only [coords, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact headAlt_false_sup (fun z hz => by simp [hz]) h₁
  · exact headAlt_false_sup (fun z hz => by simp [hz]) h₂
  · exact headAlt_false_sup (fun z hz => by simp [hz]) h₃
  · exact headAlt_false_sup (fun z hz => by simp [hz]) h₄

/-- Report Theorem CF at the corner with the general bound 13: CF holds if and only if one tree
realizes the family. There is no finiteness hypothesis on `c`. -/
theorem cf_corner_iff (c : Interp → Exit) :
    CF 13 c ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · intro hc
    cases h : rel allInterps c with
    | true => exact tree_of_rel h
    | false =>
      obtain ⟨W, hl, hW⟩ := rel_witness h
      rw [hc W hl] at hW
      exact absurd hW (by decide)
  · rintro ⟨t, ht⟩
    have : c = treeFam t := funext ht
    rw [this]
    exact cf_of_tree 13 t

/-! ## The bound 8 with visible reply-list lengths -/

/-- Root return differs from each one- or two-request cut at each row. -/
theorem root_ne_cut : ∀ e ∈ coords, ∀ f ∈ tailOpts e, ∀ z ∈ allInterps,
    cutExit [] z ≠ cutExit (e :: f.toList) z := by
  decide +kernel

/-- At a row normal at `e`, stop after `e` differs from each second request (report lines
366-370). -/
theorem stop_ne_request : ∀ e ∈ coords, ∀ f ∈ tailOpts e, ∀ z ∈ allInterps, normalAt z e = true →
    f ≠ none → cutExit [e] z ≠ cutExit (e :: f.toList) z := by
  decide +kernel

theorem tailOpts_shape (e : Coord) : ∃ f₁ f₂, tailOpts e = [none, some f₁, some f₂] := by
  cases e <;> exact ⟨_, _, rfl⟩

/-- A row where the family returns at the root refutes each first-request alternative. -/
theorem headAlt_root_row {c : Interp → Exit} {z : Interp} (h0 : c z = cutExit [] z) (e : Coord)
    (he : e ∈ coords) : headAlt [z] c e = false := by
  cases hn : normalAt z e with
  | false =>
    simp only [headAlt, List.all_cons, List.all_nil, hn, Bool.false_or, Bool.and_true,
      Bool.and_eq_false_iff]
    left
    rw [h0]
    exact decide_eq_false (root_ne_cut e he none (by cases e <;> decide) z (mem_allInterps z))
  | true =>
    obtain ⟨d, hd⟩ : ∃ d, ansAt z e = .normal d := by
      unfold normalAt at hn
      split at hn
      · exact ⟨_, by assumption⟩
      · exact absurd hn (by decide)
    refine headAlt_false_of_group d fun f hf => ⟨z, List.mem_singleton_self z, ?_⟩
    simp only [hd, decide_true, Bool.not_true, Bool.false_or, compat, h0]
    exact decide_eq_false (root_ne_cut e he f hf z (mem_allInterps z))

/-- Without a root-return row, a failed first-request alternative has a nonempty witness of at
most two rows (report lines 368-372). -/
theorem headAlt_witness_lit {c : Interp → Exit} {e : Coord} (he : e ∈ coords)
    (h : headAlt allInterps c e = false) :
    ∃ W : List Interp, W ≠ [] ∧ W.length ≤ 2 ∧ headAlt W c e = false := by
  cases h1 : allInterps.all (fun z => normalAt z e || decide (c z = cutExit [e] z)) with
  | false =>
    obtain ⟨z, -, hz⟩ := not_all h1
    refine ⟨[z], by simp, by simp, ?_⟩
    simp only [headAlt, List.all_cons, List.all_nil, hz, Bool.and_true, Bool.false_and]
  | true =>
    simp only [headAlt, h1, Bool.true_and] at h
    obtain ⟨d, -, hd⟩ := not_all h
    have hex : ∀ f ∈ tailOpts e, ∃ z : Interp, ansAt z e = .normal d ∧ compat c z e f = false := by
      intro f hf
      obtain ⟨z, -, hz⟩ := not_all (Bool.eq_false_iff.mpr (List.any_eq_false.mp hd f hf))
      refine ⟨z, ?_⟩
      cases hq : decide (ansAt z e = .normal d) with
      | false => simp [hq] at hz
      | true => simp only [hq, Bool.not_true, Bool.false_or] at hz; exact ⟨of_decide_eq_true hq, hz⟩
    obtain ⟨f₁, f₂, hT⟩ := tailOpts_shape e
    have m₀ : none ∈ tailOpts e := by rw [hT]; simp
    have m₁ : some f₁ ∈ tailOpts e := by rw [hT]; simp
    have m₂ : some f₂ ∈ tailOpts e := by rw [hT]; simp
    obtain ⟨z₀, d₀, c₀⟩ := hex none m₀
    obtain ⟨z₁, d₁, c₁⟩ := hex (some f₁) m₁
    obtain ⟨z₂, d₂, c₂⟩ := hex (some f₂) m₂
    have ex : ∀ z f, ansAt z e = .normal d → compat c z e f = false →
        (!decide (ansAt z e = .normal d) || compat c z e f) = false := by
      intro z f hz hc
      simp [hz, hc]
    cases hs : compat c z₁ e none with
    | false =>
      refine ⟨[z₁, z₂], by simp, by simp, headAlt_false_of_group d fun f hf => ?_⟩
      rw [hT] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨z₁, by simp, ex _ _ d₁ hs⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁⟩
      · exact ⟨z₂, by simp, ex _ _ d₂ c₂⟩
    | true =>
      have hstop : c z₁ = cutExit [e] z₁ := by
        simpa [compat] using hs
      have hn : normalAt z₁ e = true := by simp [normalAt, d₁]
      have c₁' : compat c z₁ e (some f₂) = false := by
        simp only [compat, hstop]
        exact decide_eq_false (stop_ne_request e he _ m₂ z₁ (mem_allInterps z₁) hn (by simp))
      refine ⟨[z₁, z₀], by simp, by simp, headAlt_false_of_group d fun f hf => ?_⟩
      rw [hT] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨z₀, by simp, ex _ _ d₀ c₀⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁'⟩

/-- If no alternative is global, a sample of at most 8 rows refutes the relation (report line
378: `n_i max(2, n_j) + n_j max(2, n_i)` with `n_i = n_j = 2`). -/
theorem rel_witness_lit {c : Interp → Exit} (h : rel allInterps c = false) :
    ∃ W : List Interp, W.length ≤ 8 ∧ rel W c = false := by
  simp only [rel, Bool.or_eq_false_iff] at h
  obtain ⟨hr, hh⟩ := h
  have hhe : ∀ e ∈ coords, headAlt allInterps c e = false := fun e he =>
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hh e he)
  obtain ⟨z₁, -, hz₁⟩ := not_all hr
  cases hroot : allInterps.any (fun z => decide (c z = cutExit [] z)) with
  | true =>
    obtain ⟨z₀, -, hz₀⟩ := List.any_eq_true.mp hroot
    refine ⟨[z₀, z₁], by simp, rel_false_of ?_ fun e he => ?_⟩
    · exact rootAlt_false_sup (F := [z₁]) (fun z hz => by simp_all) (by simp [rootAlt, hz₁])
    · exact headAlt_false_sup (F := [z₀]) (fun z hz => by simp_all)
        (headAlt_root_row (of_decide_eq_true hz₀) e he)
  | false =>
    have noroot : ∀ z, decide (c z = cutExit [] z) = false := fun z =>
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hroot z (mem_allInterps z))
    obtain ⟨W₁, n₁, l₁, h₁⟩ := headAlt_witness_lit (by decide) (hhe .iF (by decide))
    obtain ⟨W₂, -, l₂, h₂⟩ := headAlt_witness_lit (by decide) (hhe .iD (by decide))
    obtain ⟨W₃, -, l₃, h₃⟩ := headAlt_witness_lit (by decide) (hhe .jF (by decide))
    obtain ⟨W₄, -, l₄, h₄⟩ := headAlt_witness_lit (by decide) (hhe .jD (by decide))
    refine ⟨W₁ ++ W₂ ++ W₃ ++ W₄, by simp only [List.length_append]; omega, ?_⟩
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil W₁ n₁
    refine rel_false_of (rootAlt_false_sup (F := [w]) (fun z hz => by simp_all)
      (by simp [rootAlt, noroot w])) ?_
    intro e he
    simp only [coords, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₁
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₂
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₃
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₄

/-- Report Theorem CF at the corner with the bound 8 from visible reply-list lengths. -/
theorem cf_lit_corner_iff (c : Interp → Exit) :
    CF 8 c ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · intro hc
    cases h : rel allInterps c with
    | true => exact tree_of_rel h
    | false =>
      obtain ⟨W, hl, hW⟩ := rel_witness_lit h
      rw [hc W hl] at hW
      exact absurd hW (by decide)
  · rintro ⟨t, ht⟩
    have : c = treeFam t := funext ht
    rw [this]
    exact cf_of_tree 8 t

/-! ## Pins for the relation -/

theorem rel_single_bad : ∀ z ∈ allInterps, rel [z] badExit = true := by
  decide +kernel

/-- The W family is not a tree family. -/
theorem badExit_not_tree : ¬ ∃ t : Tree, ∀ Φ, badExit Φ = forget (eval t Φ) := fun h => by
  have := (legalProbe_corner_iff badExit).mpr h
  rw [bad_not_legalProbe] at this
  exact absurd this (by decide)

/-- CF at the bound 1 accepts the W family, which no tree realizes: one row is pointwise a tree
run. -/
theorem cf_one_admits_bad : CF 1 badExit ∧ ¬ ∃ t : Tree, ∀ Φ, badExit Φ = forget (eval t Φ) := by
  refine ⟨fun F hF => ?_, badExit_not_tree⟩
  match F, hF with
  | [], _ => rfl
  | [z], _ => exact rel_single_bad z (mem_allInterps z)

/-- The two rows `ΦR` and `ΦV` refute the W family. -/
theorem bad_two_rows : rel [ΦR, ΦV] badExit = false := by
  decide +kernel

/-! ## Exact arity at the corner -/

/-- The family `c` agrees with one tree of `allTrees` on each row of `F`. -/
def RealOn (F : List Interp) (c : Interp → Exit) : Prop :=
  ∃ t ∈ allTrees, ∀ z ∈ F, c z = forget (eval t z)

instance (F : List Interp) (c : Interp → Exit) : Decidable (RealOn F c) :=
  inferInstanceAs (Decidable (∃ t ∈ allTrees, ∀ z ∈ F, c z = forget (eval t z)))

/-- The relation on `F` reads the family only on the rows of `F`. -/
theorem rel_congr {F : List Interp} {c c' : Interp → Exit} (h : ∀ z ∈ F, c z = c' z) :
    rel F c = rel F c' := by
  have hr : rootAlt F c = rootAlt F c' := all_congr_mem fun z hz => by rw [h z hz]
  have hh : headAlt F c = headAlt F c' := by
    funext e
    unfold headAlt compat
    congr 1
    · exact all_congr_mem fun z hz => by rw [h z hz]
    · congr 1
      funext d
      congr 1
      funext f
      exact all_congr_mem fun z hz => by rw [h z hz]
  rw [rel, rel, hr, hh]

/-- An alternative of the relation on the sample `F` gives a tree that agrees with the family on
`F`. With `F = allInterps` this is `tree_of_rel`. -/
theorem tree_of_rel_on {F : List Interp} {c : Interp → Exit} (h : rel F c = true) :
    ∃ t : Tree, ∀ z ∈ F, c z = forget (eval t z) := by
  simp only [rel, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨e, he, h⟩
  · refine ⟨.ret, fun z hz => ?_⟩
    have := List.all_eq_true.mp h z hz
    rw [decide_eq_true_eq] at this
    rw [this]
    rfl
  · simp only [headAlt, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have opt : ∀ d, ∃ f ∈ tailOpts e, ∀ z ∈ F, ansAt z e = .normal d →
        compat c z e f = true := by
      intro d
      obtain ⟨f, hf, hF⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d (mem_reps d))
      refine ⟨f, hf, fun z hz hd => ?_⟩
      have := List.all_eq_true.mp hF z hz
      simpa [hd] using this
    obtain ⟨gt, hgt, Ht⟩ := opt (.bool true)
    obtain ⟨gf, hgf, Hf⟩ := opt (.bool false)
    obtain ⟨gu, hgu, Hu⟩ := opt .unit
    refine ⟨pickTree e gt gf gu, fun z hz => ?_⟩
    rw [pickTree_eval e he gt hgt gf hgf gu hgu z (mem_allInterps z)]
    have hz1 := List.all_eq_true.mp h1 z hz
    cases ha : ansAt z e with
    | normal d =>
      have key : compat c z e (pickOpt gt gf gu d) = true := by
        rcases d with (_ | _) | _
        · exact Hf z hz ha
        · exact Ht z hz ha
        · exact Hu z hz ha
      simp only [compat, decide_eq_true_eq] at key
      simp only [pickList, ha]
      exact key
    | refuse | fault | diverge =>
      simp only [normalAt, ha, Bool.false_or, decide_eq_true_eq] at hz1
      simp only [pickList, ha]
      exact hz1

/-- The relation on a sample is realizability on the sample: `rel F c` holds if and only if one
tree agrees with `c` on each row of `F`. -/
theorem rel_real (F : List Interp) (c : Interp → Exit) : rel F c = true ↔ RealOn F c := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := tree_of_rel_on h
    exact ⟨t, mem_allTrees t, ht⟩
  · rintro ⟨t, -, ht⟩
    rw [rel_congr (c' := treeFam t) ht]
    exact rel_sub (fun z _ => mem_allInterps z) (rel_tree t (mem_allTrees t))

/-- Anchor row 1: `i.F = true`, `i.D` normal, `j.F = false`, `j.D` normal. This is the row
`probeF₁` of `Minerva.Affect.TrajectoryTwoPortFaithful`, which this module does not import. -/
def anchor1 : Interp := ⟨.normal true, .normal, .normal false, .normal⟩

/-- Anchor row 2: `i.F = false`, `i.D` refuses, `j.F = true`, `j.D` faults (`probeF₂`). -/
def anchor2 : Interp := ⟨.normal false, .refuse, .normal true, .fault⟩

/-- The two anchor rows separate the 25 trees under `forget` (`forget_probe_separates`). -/
theorem anchor_separates : ∀ t ∈ allTrees, ∀ t' ∈ allTrees,
    forget (eval t anchor1) = forget (eval t' anchor1) →
      forget (eval t anchor2) = forget (eval t' anchor2) → t = t' := by
  decide

/-- CF at the bound 3 holds if and only if one tree realizes the family. The two anchor
rows fix the tree, and one more row reads each value. -/
theorem cf_three_corner_iff (c : Interp → Exit) :
    CF 3 c ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := by
  constructor
  · intro hc
    obtain ⟨t, -, ht⟩ := (rel_real _ c).mp (hc [anchor1, anchor2] (by decide))
    refine ⟨t, fun Φ => ?_⟩
    obtain ⟨t', -, ht'⟩ := (rel_real _ c).mp (hc [anchor1, anchor2, Φ] (by simp))
    have h1 := (ht anchor1 (by simp)).symm.trans (ht' anchor1 (by simp))
    have h2 := (ht anchor2 (by simp)).symm.trans (ht' anchor2 (by simp))
    have := anchor_separates t (mem_allTrees t) t' (mem_allTrees t') h1 h2
    subst this
    exact ht' Φ (by simp)
  · rintro ⟨t, ht⟩
    have : c = treeFam t := funext ht
    rw [this]
    exact cf_of_tree 3 t

/-- A family with a common realizer for every two rows meets CF at the bound 2. -/
theorem cf_two_of_pairwise {c : Interp → Exit}
    (h : ∀ Φ Ψ, ∃ t : Tree, c Φ = forget (eval t Φ) ∧ c Ψ = forget (eval t Ψ)) : CF 2 c := by
  intro F hF
  match F, hF with
  | [], _ => rfl
  | [z], _ =>
    obtain ⟨t, h1, -⟩ := h z z
    exact (rel_real _ c).mpr ⟨t, mem_allTrees t, fun y hy => by
      rw [List.mem_singleton] at hy
      exact hy ▸ h1⟩
  | [z, w], _ =>
    obtain ⟨t, h1, h2⟩ := h z w
    exact (rel_real _ c).mpr ⟨t, mem_allTrees t, fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h1
      · exact h2⟩

/-- A sample on which the relation fails refutes each tree. -/
theorem not_tree_of_rel_false {F : List Interp} {c : Interp → Exit} (h : rel F c = false) :
    ¬ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) := fun ⟨t, ht⟩ => by
  rw [(rel_real F c).mpr ⟨t, mem_allTrees t, fun z _ => ht z⟩] at h
  exact absurd h (by decide)

/-- The mirror of `collapsed` under the exchange of `i` and `j`: an abnormal `j.D` answer, else
an abnormal `i.D` answer, else `[unit]`. -/
def collapsedJ (Φ : Interp) : Exit :=
  match Φ.jD, Φ.iD with
  | .refuse, _ => .refuse
  | .fault, _ => .fault
  | .diverge, _ => .diverge
  | .normal, .refuse => .refuse
  | .normal, .fault => .fault
  | .normal, .diverge => .diverge
  | .normal, .normal => .normal [.unit]

/-- Enter `j.D`, then `i.D`, and return: the mirror of `qTree`. -/
def qTreeJ : Tree := .enterD .j (some .D)

/-- At each row, at least two of `rTree`, `qTreeJ`, `pTree` agree with `collapsedJ`. -/
theorem collapsedJ_cover : ∀ Φ ∈ allInterps,
    (collapsedJ Φ = forget (eval rTree Φ) ∧ collapsedJ Φ = forget (eval qTreeJ Φ)) ∨
      (collapsedJ Φ = forget (eval qTreeJ Φ) ∧ collapsedJ Φ = forget (eval pTree Φ)) ∨
      (collapsedJ Φ = forget (eval rTree Φ) ∧ collapsedJ Φ = forget (eval pTree Φ)) := by
  decide +kernel

/-- Every two rows have a common realizer of `collapsedJ`. -/
theorem collapsedJ_pairwise (Φ Ψ : Interp) :
    ∃ t : Tree, collapsedJ Φ = forget (eval t Φ) ∧ collapsedJ Ψ = forget (eval t Ψ) := by
  rcases collapsedJ_cover Φ (mem_allInterps Φ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases collapsedJ_cover Ψ (mem_allInterps Ψ) with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
  first
  | exact ⟨rTree, by assumption, by assumption⟩
  | exact ⟨qTreeJ, by assumption, by assumption⟩
  | exact ⟨pTree, by assumption, by assumption⟩

/-- The refuting triple `(T, u, T, u)`, `(T, u, T, R)`, `(T, R, T, u)` (`row₁`, `row₂`,
`row₃`) refutes both peek families. -/
theorem peek_three_rows :
    rel [row₁, row₂, row₃] collapsed = false ∧ rel [row₁, row₂, row₃] collapsedJ = false := by
  decide +kernel

/-- the two peek families `collapsed` and `collapsedJ` meet CF at the bound 2, and no
tree realizes them. -/
theorem cf_two_admits_peek :
    (CF 2 collapsed ∧ ¬ ∃ t : Tree, ∀ Φ, collapsed Φ = forget (eval t Φ)) ∧
      (CF 2 collapsedJ ∧ ¬ ∃ t : Tree, ∀ Φ, collapsedJ Φ = forget (eval t Φ)) := by
  refine ⟨⟨cf_two_of_pairwise fun Φ Ψ => ?_, fun ⟨t, ht⟩ =>
      collapsed_not_tree ⟨t, fun Φ => (ht Φ).symm⟩⟩,
    cf_two_of_pairwise collapsedJ_pairwise, not_tree_of_rel_false peek_three_rows.2⟩
  obtain ⟨t, h1, h2⟩ := collapsed_pairwise Φ Ψ
  exact ⟨t, h1.symm, h2.symm⟩

/-- at the corner: 3 is the least bound at which CF selects the tree families. -/
theorem cf_exact_arity :
    (∀ c : Interp → Exit, CF 3 c ↔ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ)) ∧
      ∃ c : Interp → Exit, CF 2 c ∧ ¬ ∃ t : Tree, ∀ Φ, c Φ = forget (eval t Φ) :=
  ⟨cf_three_corner_iff, collapsed, cf_two_admits_peek.1⟩

/-! ## The six-row core -/

/-- The six rows of the core, in the columns `i.F`, `i.D`, `j.F`, `j.D`:
`(R, R, F, Q)`, `(T, R, R, u)`, `(R, u, T, R)`, `(T, R, F, R)`, `(F, R, T, R)`, `(F, R, Q, Q)`. -/
def core6 : List Interp :=
  [⟨.refuse, .refuse, .normal false, .fault⟩,
   ⟨.normal true, .refuse, .refuse, .normal⟩,
   ⟨.refuse, .normal, .normal true, .refuse⟩,
   ⟨.normal true, .refuse, .normal false, .refuse⟩,
   ⟨.normal false, .refuse, .normal true, .refuse⟩,
   ⟨.normal false, .refuse, .fault, .fault⟩]

/-- The core labels: the sixth row faults, each other row refuses. -/
def coreLabel (Φ : Interp) : Exit :=
  if Φ = ⟨.normal false, .refuse, .fault, .fault⟩ then .fault else .refuse

/-- The deletion witnesses, in the order of `core6`: `j.D; i.D`, then `i.F; j.D` on each datum,
`j.F; i.D` on each datum, `i.F` with `j.F` after `true` and `j.D` after `false`, `j.F` with
`i.F` after `true` and `i.D` after `false`, and `i.D; j.D`. -/
def coreWit : List Tree :=
  [.enterD .j (some .D), .enterF .i (some .D) (some .D), .enterF .j (some .D) (some .D),
   .enterF .i (some .F) (some .D), .enterF .j (some .F) (some .D), .enterD .i (some .D)]

theorem core6_length : core6.length = 6 := rfl

theorem core6_nodup : core6.Nodup := by
  decide

/-- No tree realizes the core labels on the six rows. -/
theorem core6_not_real : ¬ RealOn core6 coreLabel := by
  decide +kernel

/-- Each witness realizes the core labels on the other five rows. -/
theorem core6_witness : ∀ p ∈ core6.zip coreWit,
    ∀ y ∈ core6.erase p.1, coreLabel y = forget (eval p.2 y) := by
  decide +kernel

/-- Each deletion of one row leaves a realizable sample. -/
theorem core6_delete : ∀ y ∈ core6, RealOn (core6.erase y) coreLabel := by
  decide +kernel

/-- a sample of six rows with labels that no tree realizes, and each of its five-row
deletions is realizable. -/
theorem corner_core6 : ∃ (Y : List Interp) (c : Interp → Exit),
    Y.length = 6 ∧ ¬ RealOn Y c ∧ ∀ y ∈ Y, RealOn (Y.erase y) c :=
  ⟨core6, coreLabel, core6_length, core6_not_real, core6_delete⟩

theorem realOn_sub {F G : List Interp} {c : Interp → Exit} (hs : ∀ z ∈ F, z ∈ G)
    (h : RealOn G c) : RealOn F c :=
  let ⟨t, ht, h'⟩ := h
  ⟨t, ht, fun z hz => h' z (hs z hz)⟩

/-- A member other than `b` stays after the erasure of `b`. The proof does not use
`Classical.choice`. -/
theorem mem_erase_ne {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {l : List α}, a ∈ l → a ∈ l.erase b
  | x :: l, h => by
    rw [List.erase_cons]
    cases hx : (x == b) with
    | true =>
      have hxb : x = b := of_decide_eq_true hx
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd hxb hab
      · exact h
    | false =>
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_erase_ne hab h)

/-- The erasure of a member removes one element. -/
theorem length_erase_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (l.erase a).length + 1 = l.length
  | x :: l, h => by
    rw [List.erase_cons]
    cases hx : (x == a) with
    | true => rfl
    | false =>
      have hxa : x ≠ a := of_decide_eq_false hx
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hxa
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [length_erase_mem h]

/-- A list without duplicates inside `F` is not longer than `F`. -/
theorem length_le_of_nodup_sub {α : Type} [DecidableEq α] :
    ∀ {l F : List α}, l.Nodup → (∀ y ∈ l, y ∈ F) → l.length ≤ F.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, F, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ F := hs a (List.mem_cons_self ..)
    have ih := length_le_of_nodup_sub (F := F.erase a) hn.2 fun y hy =>
      mem_erase_ne (fun e : y = a => hn.1 (e ▸ hy)) (hs y (List.mem_cons_of_mem _ hy))
    have := length_erase_mem ha
    simp only [List.length_cons]
    omega

/-- On the legal subdomain `core6`, the relation holds on each sample of at most five rows and
fails on the six rows. So no law that reads at most five rows of `core6` at a time is complete
there, and the least such arity at the corner is at least 6. -/
theorem core6_arity_five :
    (∀ F : List Interp, F.length ≤ 5 → (∀ z ∈ F, z ∈ core6) → rel F coreLabel = true) ∧
      rel core6 coreLabel = false := by
  refine ⟨fun F hl hs => ?_, ?_⟩
  · have hy : ∃ y ∈ core6, y ∉ F := Decidable.byContradiction fun hn => by
      have hall : ∀ y ∈ core6, y ∈ F := fun y hy =>
        Decidable.byContradiction fun hm => hn ⟨y, hy, hm⟩
      have := length_le_of_nodup_sub core6_nodup hall
      rw [core6_length] at this
      omega
    obtain ⟨y, hy, hyF⟩ := hy
    refine (rel_real F coreLabel).mpr (realOn_sub (fun z hz => ?_) (core6_delete y hy))
    exact mem_erase_ne (fun e : z = y => hyF (e ▸ hz)) (hs z hz)
  · cases h : rel core6 coreLabel
    · rfl
    · exact absurd ((rel_real _ _).mp h) core6_not_real

/-! ## The literal bound on an arbitrary row list -/

/-- `headAlt_witness_lit` on an arbitrary row list `U`: without a root-return row, a failed
first-request alternative on `U` has a nonempty witness of at most two rows of `U`. The proof
reads `U` only through membership scans. -/
theorem headAlt_witness_lit_on {U : List Interp} {c : Interp → Exit} {e : Coord}
    (he : e ∈ coords) (h : headAlt U c e = false) :
    ∃ W : List Interp, W ≠ [] ∧ W.length ≤ 2 ∧ (∀ z ∈ W, z ∈ U) ∧ headAlt W c e = false := by
  cases h1 : U.all (fun z => normalAt z e || decide (c z = cutExit [e] z)) with
  | false =>
    obtain ⟨z, hzU, hz⟩ := not_all h1
    refine ⟨[z], by simp, by simp, fun y hy => by simp_all, ?_⟩
    simp only [headAlt, List.all_cons, List.all_nil, hz, Bool.and_true, Bool.false_and]
  | true =>
    simp only [headAlt, h1, Bool.true_and] at h
    obtain ⟨d, -, hd⟩ := not_all h
    have hex : ∀ f ∈ tailOpts e, ∃ z ∈ U, ansAt z e = .normal d ∧ compat c z e f = false := by
      intro f hf
      obtain ⟨z, hzU, hz⟩ := not_all (Bool.eq_false_iff.mpr (List.any_eq_false.mp hd f hf))
      refine ⟨z, hzU, ?_⟩
      cases hq : decide (ansAt z e = .normal d) with
      | false => simp [hq] at hz
      | true => simp only [hq, Bool.not_true, Bool.false_or] at hz; exact ⟨of_decide_eq_true hq, hz⟩
    obtain ⟨f₁, f₂, hT⟩ := tailOpts_shape e
    have m₀ : none ∈ tailOpts e := by rw [hT]; simp
    have m₁ : some f₁ ∈ tailOpts e := by rw [hT]; simp
    have m₂ : some f₂ ∈ tailOpts e := by rw [hT]; simp
    obtain ⟨z₀, u₀, d₀, c₀⟩ := hex none m₀
    obtain ⟨z₁, u₁, d₁, c₁⟩ := hex (some f₁) m₁
    obtain ⟨z₂, u₂, d₂, c₂⟩ := hex (some f₂) m₂
    have ex : ∀ z f, ansAt z e = .normal d → compat c z e f = false →
        (!decide (ansAt z e = .normal d) || compat c z e f) = false := by
      intro z f hz hc
      simp [hz, hc]
    cases hs : compat c z₁ e none with
    | false =>
      refine ⟨[z₁, z₂], by simp, by simp, fun y hy => ?_, headAlt_false_of_group d fun f hf => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact u₁
        · exact u₂
      rw [hT] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨z₁, by simp, ex _ _ d₁ hs⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁⟩
      · exact ⟨z₂, by simp, ex _ _ d₂ c₂⟩
    | true =>
      have hstop : c z₁ = cutExit [e] z₁ := by
        simpa [compat] using hs
      have hn : normalAt z₁ e = true := by simp [normalAt, d₁]
      have c₁' : compat c z₁ e (some f₂) = false := by
        simp only [compat, hstop]
        exact decide_eq_false (stop_ne_request e he _ m₂ z₁ (mem_allInterps z₁) hn (by simp))
      refine ⟨[z₁, z₀], by simp, by simp, fun y hy => ?_, headAlt_false_of_group d fun f hf => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact u₁
        · exact u₀
      rw [hT] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨z₀, by simp, ex _ _ d₀ c₀⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁⟩
      · exact ⟨z₁, by simp, ex _ _ d₁ c₁'⟩

/-- `rel_witness_lit` on an arbitrary row list `U`: if the relation fails on `U`, at most 8 rows
of `U` refute it. -/
theorem rel_witness_lit_on {U : List Interp} {c : Interp → Exit} (h : rel U c = false) :
    ∃ W : List Interp, W.length ≤ 8 ∧ (∀ z ∈ W, z ∈ U) ∧ rel W c = false := by
  simp only [rel, Bool.or_eq_false_iff] at h
  obtain ⟨hr, hh⟩ := h
  have hhe : ∀ e ∈ coords, headAlt U c e = false := fun e he =>
    Bool.eq_false_iff.mpr (List.any_eq_false.mp hh e he)
  obtain ⟨z₁, u₁, hz₁⟩ := not_all hr
  cases hroot : U.any (fun z => decide (c z = cutExit [] z)) with
  | true =>
    obtain ⟨z₀, u₀, hz₀⟩ := List.any_eq_true.mp hroot
    refine ⟨[z₀, z₁], by simp, fun y hy => ?_, rel_false_of ?_ fun e he => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact u₀
      · exact u₁
    · exact rootAlt_false_sup (F := [z₁]) (fun z hz => by simp_all) (by simp [rootAlt, hz₁])
    · exact headAlt_false_sup (F := [z₀]) (fun z hz => by simp_all)
        (headAlt_root_row (of_decide_eq_true hz₀) e he)
  | false =>
    have noroot : ∀ z ∈ U, decide (c z = cutExit [] z) = false := fun z hz =>
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hroot z hz)
    obtain ⟨W₁, n₁, l₁, s₁, h₁⟩ := headAlt_witness_lit_on (by decide) (hhe .iF (by decide))
    obtain ⟨W₂, -, l₂, s₂, h₂⟩ := headAlt_witness_lit_on (by decide) (hhe .iD (by decide))
    obtain ⟨W₃, -, l₃, s₃, h₃⟩ := headAlt_witness_lit_on (by decide) (hhe .jF (by decide))
    obtain ⟨W₄, -, l₄, s₄, h₄⟩ := headAlt_witness_lit_on (by decide) (hhe .jD (by decide))
    refine ⟨W₁ ++ W₂ ++ W₃ ++ W₄, by simp only [List.length_append]; omega, fun y hy => ?_, ?_⟩
    · simp only [List.mem_append] at hy
      rcases hy with ((hy | hy) | hy) | hy
      · exact s₁ y hy
      · exact s₂ y hy
      · exact s₃ y hy
      · exact s₄ y hy
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil W₁ n₁
    refine rel_false_of (rootAlt_false_sup (F := [w]) (fun z hz => by simp_all)
      (by simp [rootAlt, noroot w (s₁ w hw)])) ?_
    intro e he
    simp only [coords, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₁
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₂
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₃
    · exact headAlt_false_sup (fun z hz => by simp [hz]) h₄

/-- the hereditary cap 8 at the corner. A list of distinct rows that no tree realizes, with
each deletion of one row realizable, has at most 8 rows. This is the argument of
`core6_arity_five` with the bound 8 of `rel_witness_lit_on`. -/
theorem core_length_le_eight {Y : List Interp} {c : Interp → Exit} (hn : Y.Nodup)
    (hY : ¬ RealOn Y c) (hd : ∀ y ∈ Y, RealOn (Y.erase y) c) : Y.length ≤ 8 := by
  have hr : rel Y c = false := by
    cases h : rel Y c
    · rfl
    · exact absurd ((rel_real _ _).mp h) hY
  obtain ⟨W, hl, hs, hW⟩ := rel_witness_lit_on hr
  have hall : ∀ y ∈ Y, y ∈ W := fun y hy => Decidable.byContradiction fun hyW => by
    have := realOn_sub (fun z hz => mem_erase_ne (fun e : z = y => hyW (e ▸ hz)) (hs z hz))
      (hd y hy)
    rw [← rel_real] at this
    rw [this] at hW
    exact absurd hW (by decide)
  exact (length_le_of_nodup_sub hn hall).trans hl

end Minerva.Affect.TrajectoryTwoPortSymbols

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.mem_tags' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.mem_tags

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.LegalProbeS' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.LegalProbeS

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_RV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_RV

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_RV_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_RV_eq

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.all_congr_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.all_congr_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.LPOf_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.LPOf_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.scheduleT_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.scheduleT_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_requested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_sound

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.decodeT_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.decodeT_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.scheduleS_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.some_of_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.some_of_all

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.tab_eq_requested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.tab_eq_requested

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.forget_treeOfTab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.forget_treeOfTab

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rq_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rq_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.ternary_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.ternary_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.legalProbeS_indep

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rowsR_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rowsR_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_collapse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_collapse

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_distinct_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_distinct_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.full_distinct_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.full_distinct_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_collapse_fails_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.oneTag_collapse_fails_full

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.bad_profileS' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.bad_profileS

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.swapCode_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.swapCode_unsound

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.swapOrder_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.swapOrder_unsound

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.all_of_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.all_of_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_tree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_of_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_of_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_sound

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_sound_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_sound_lit

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.pickTree_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.pickTree_eval

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.tree_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.tree_of_rel

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.finite_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.finite_witness

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.not_all' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.not_all

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_witness

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_false_of_group' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_false_of_group

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_false_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rootAlt_false_sup

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_false_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_false_sup

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_false_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_false_of

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.root_ne_cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.root_ne_cut

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.stop_ne_request' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.stop_ne_request

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.tailOpts_shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.tailOpts_shape

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_root_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_root_row

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness_lit

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness_lit

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_lit_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_lit_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_single_bad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_single_bad

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.badExit_not_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.badExit_not_tree

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_one_admits_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_one_admits_bad

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.bad_two_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.bad_two_rows

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.RealOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.RealOn

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.tree_of_rel_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.tree_of_rel_on

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_real

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.anchor_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.anchor_separates

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_three_corner_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_three_corner_iff

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_two_of_pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_two_of_pairwise

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.not_tree_of_rel_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.not_tree_of_rel_false

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ_cover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ_cover

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ_pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.collapsedJ_pairwise

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.peek_three_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.peek_three_rows

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_two_admits_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_two_admits_peek

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.cf_exact_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.cf_exact_arity

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_length

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_not_real' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_not_real

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_witness

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_delete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_delete

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.corner_core6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.corner_core6

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.realOn_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.realOn_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.mem_erase_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.mem_erase_ne

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.length_erase_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.length_erase_mem

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.length_le_of_nodup_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.length_le_of_nodup_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core6_arity_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core6_arity_five

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness_lit_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.headAlt_witness_lit_on

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness_lit_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.rel_witness_lit_on

/-- info: 'Minerva.Affect.TrajectoryTwoPortSymbols.core_length_le_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortSymbols.core_length_le_eight

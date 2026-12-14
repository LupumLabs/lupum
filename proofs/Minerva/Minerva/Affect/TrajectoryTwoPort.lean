import Minerva.Affect.Trajectory

/-!
# The two-entry corner of returning owned commands

This module is a finite model of the two-entry corner (report lines 399-462). It
records which runs one view tree realizes, and which families no view tree realizes.

Setting. Two entry identities `i` and `j` with empty captures. Each identity has two
operations: force `F` with a Boolean reply and discard `D` with a unit reply. Residual packets
are empty. A body answer is a normal reply, refuse, fault (nothing stranded) or diverge. An
`Interp` gives one answer for each identity and operation (400 interpretations). A `Tree` is a
deterministic view tree: at most two entries, no re-entry, and the return datum is the list of
observed replies (25 trees). `eval` gives the enriched play: the ordered entries with their
answers, the exit, and the custody of the unentered identities. `forget` (the map `U`)
forgets the entries and the custody. `conj` is the client map that reads the returned replies
as one Boolean.

* `example_true`, `example_false`: `exTree` is the report's response-dependent term. It enters
  `i.F`; on `true` it enters `j.F`, on `false` it enters `j.D`. `example_jD_unselected`: the
  unseen `j.D` does not change the play on `true`. `fault_keeps_unentered`: if
  `i.F` refuses, faults or diverges, one entry occurs and `j` stays in custody.
* `unselected_invariant`: for every tree and every two interpretations that agree on each
  requested answer, the plays are equal. `eval_legal`: every play has at most two entries and
  no re-entry. `allTrees` lists the 25 trees (`mem_allTrees`, `allTrees_nodup`) and
  `allInterps` the 400 interpretations (`mem_allInterps`, `allInterps_nodup`).
* `early_return_keeps_j`: a tree that returns after `i.F` keeps `j` unentered.
* The W family `bad`: enter `i.F`, then `j.F` if the unseen `j.D` refuses, else `j.D`.
  `bad_pointwise`: each run is the run of some tree. `bad_prefix`: the runs at `ΦR` and `ΦV`
  have the same first entry and different second requests. `bad_not_uniform`: no tree realizes
  both runs; `bad_not_uniform_all`: no tree realizes the family.
* `order_pin` (report line 284): `i` then `j` and `j` then `i` have the same public answer on
  all-true replies and different plays. Their public families differ at `ΦSep`
  (`i.F` refuses, `j.F` diverges), and `order_count`: on 192 of the 400 interpretations.

Non-claims. Empty captures and empty residual packets only: no bundles, no physical controller
actions, no spectators, no valuation change. No two-port characterization for arbitrary
captures, no packet category, no `Adm` theorem and no Rust type. A tree is a model
of a view-uniform strategy at this corner; it is not a judgment on `Cmd` (the rule
stands).
-/

namespace Minerva.Affect.TrajectoryTwoPort

/-! ## Identities, operations and answers -/

/-- The two entry identities. -/
inductive Ident
  | i
  | j
  deriving DecidableEq

/-- The other identity. -/
def Ident.other : Ident → Ident
  | .i => .j
  | .j => .i

/-- The two operations: force and discard. -/
inductive Op
  | F
  | D
  deriving DecidableEq

/-- A normal reply: a Boolean for force, unit for discard. -/
inductive Rep
  | bool (b : Bool)
  | unit
  deriving DecidableEq

/-- A body answer at the empty capture. A fault strands nothing. -/
inductive Ans
  | normal (y : Rep)
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- A force answer: a Boolean reply or an abnormal exit. -/
inductive AnsF
  | normal (b : Bool)
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- A discard answer: a unit reply or an abnormal exit. -/
inductive AnsD
  | normal
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- A force answer as a body answer. -/
def AnsF.toAns : AnsF → Ans
  | .normal b => .normal (.bool b)
  | .refuse => .refuse
  | .fault => .fault
  | .diverge => .diverge

/-- A discard answer as a body answer. -/
def AnsD.toAns : AnsD → Ans
  | .normal => .normal .unit
  | .refuse => .refuse
  | .fault => .fault
  | .diverge => .diverge

/-- An interpretation: one independent answer for each identity and operation. The tree cannot
read it as a table. -/
structure Interp where
  iF : AnsF
  iD : AnsD
  jF : AnsF
  jD : AnsD
  deriving DecidableEq

/-- The answer of an identity and an operation. -/
def Interp.get (Φ : Interp) : Ident → Op → Ans
  | .i, .F => Φ.iF.toAns
  | .i, .D => Φ.iD.toAns
  | .j, .F => Φ.jF.toAns
  | .j, .D => Φ.jD.toAns

/-! ## View trees and plays -/

/-- A deterministic view tree with at most two entries and no re-entry. `enterF x kt kf` enters
`x.F`; after the reply `true` it follows `kt`, after `false` it follows `kf`. `enterD x k` enters
`x.D` and follows `k`. A follow-up `none` returns; `some o` enters the other identity with `o`
and then returns. The return datum is the list of observed replies. -/
inductive Tree
  | ret
  | enterF (x : Ident) (kt kf : Option Op)
  | enterD (x : Ident) (k : Option Op)
  deriving DecidableEq

/-- An accepted entry with the selected body answer. -/
structure Step where
  who : Ident
  op : Op
  ans : Ans
  deriving DecidableEq

/-- The exit of a play. A normal exit carries the return datum. -/
inductive Exit
  | normal (data : List Rep)
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- An enriched play: ordered entries with answers, the exit, and the unentered identities in
custody (returned owners at a normal exit, terminal custody at an abnormal exit). -/
structure Play where
  steps : List Step
  exit : Exit
  custody : List Ident
  deriving DecidableEq

/-- The identities that a step list did not enter. -/
def unentered (s : List Step) : List Ident :=
  [Ident.i, Ident.j].filter fun x => !(s.any fun e => e.who == x)

/-- The normal replies of a step list, in order. -/
def replies (s : List Step) : List Rep :=
  s.filterMap fun e => match e.ans with
    | .normal y => some y
    | _ => none

/-- Return: the datum is the list of observed replies. -/
def retPlay (s : List Step) : Play := ⟨s, .normal (replies s), unentered s⟩

/-- Enter `x.o` with the selected answer `a`. A normal reply goes to the continuation; an
abnormal answer stops the play with its tag and the custody record. -/
def enterA (s : List Step) (x : Ident) (o : Op) (a : Ans) (k : Rep → List Step → Play) :
    Play :=
  match a with
  | .normal y => k y (s ++ [⟨x, o, a⟩])
  | .refuse => ⟨s ++ [⟨x, o, a⟩], .refuse, unentered (s ++ [⟨x, o, a⟩])⟩
  | .fault => ⟨s ++ [⟨x, o, a⟩], .fault, unentered (s ++ [⟨x, o, a⟩])⟩
  | .diverge => ⟨s ++ [⟨x, o, a⟩], .diverge, unentered (s ++ [⟨x, o, a⟩])⟩

/-- The follow-up after the first entry at `x`: return, or enter the other identity and
return. -/
def second (Φ : Interp) (x : Ident) (k : Option Op) (s : List Step) : Play :=
  match k with
  | none => retPlay s
  | some o => enterA s x.other o (Φ.get x.other o) fun _ s' => retPlay s'

/-- The branch selector after a force reply. -/
def branch (kt kf : Option Op) (y : Rep) : Option Op := if y = .bool true then kt else kf

/-- The enriched play of a tree under an interpretation. -/
def eval : Tree → Interp → Play
  | .ret, _ => retPlay []
  | .enterF x kt kf, Φ => enterA [] x .F (Φ.get x .F) fun y s => second Φ x (branch kt kf y) s
  | .enterD x k, Φ => enterA [] x .D (Φ.get x .D) fun _ s => second Φ x k s

/-- The public answer: the exit with its datum. Entries and custody are forgotten. -/
def forget (p : Play) : Exit := p.exit

/-- A public Boolean answer. -/
inductive Pub
  | normal (b : Bool)
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- The client map: a normal datum is `true` when no reply is `false`. -/
def conj : Exit → Pub
  | .normal ys => .normal (ys.all fun y => y != .bool false)
  | .refuse => .refuse
  | .fault => .fault
  | .diverge => .diverge

/-! ## The response-dependent term -/

/-- The report's term: enter `i.F`; on `true` enter `j.F`, on `false` enter `j.D`. -/
def exTree : Tree := .enterF .i (some .F) (some .D)

/-- On `true` the term enters `j.F` and returns both replies; both identities are entered. -/
theorem example_true (Φ : Interp) (b : Bool) (hi : Φ.iF = .normal true)
    (hj : Φ.jF = .normal b) :
    eval exTree Φ = ⟨[⟨.i, .F, .normal (.bool true)⟩, ⟨.j, .F, .normal (.bool b)⟩],
      .normal [.bool true, .bool b], []⟩ := by
  obtain ⟨iF, iD, jF, jD⟩ := Φ
  simp only at hi hj
  subst hi hj
  rfl

/-- On `false` the term enters `j.D` and returns the false reply and unit. -/
theorem example_false (Φ : Interp) (hi : Φ.iF = .normal false) (hj : Φ.jD = .normal) :
    eval exTree Φ = ⟨[⟨.i, .F, .normal (.bool false)⟩, ⟨.j, .D, .normal .unit⟩],
      .normal [.bool false, .unit], []⟩ := by
  obtain ⟨iF, iD, jF, jD⟩ := Φ
  simp only at hi hj
  subst hi hj
  rfl

/-- The unseen `j.D` does not change the term's play on the reply `true`. -/
theorem example_jD_unselected (Φ : Interp) (a : AnsD) (hi : Φ.iF = .normal true) :
    eval exTree { Φ with jD := a } = eval exTree Φ := by
  obtain ⟨iF, iD, jF, jD⟩ := Φ
  simp only at hi
  subst hi
  rcases jF with (_ | _) | _ | _ | _ <;> rfl

/-- If `i.F` refuses, faults or diverges, a tree that enters `i.F` first stops after one entry
with the same tag, and `j` stays in custody. -/
theorem fault_keeps_unentered (kt kf : Option Op) (Φ : Interp)
    (h : ∀ b, Φ.iF ≠ .normal b) :
    (eval (.enterF .i kt kf) Φ).steps = [⟨.i, .F, Φ.iF.toAns⟩] ∧
      (eval (.enterF .i kt kf) Φ).custody = [.j] ∧
      (eval (.enterF .i kt kf) Φ).exit ≠ .normal [] := by
  obtain ⟨iF, iD, jF, jD⟩ := Φ
  cases iF with
  | normal b => exact absurd rfl (h b)
  | refuse => exact ⟨rfl, rfl, fun h => by cases h⟩
  | fault => exact ⟨rfl, rfl, fun h => by cases h⟩
  | diverge => exact ⟨rfl, rfl, fun h => by cases h⟩

/-- The report's term is one of the trees, and its abnormal first answer keeps `j`. -/
theorem example_fault (Φ : Interp) (h : ∀ b, Φ.iF ≠ .normal b) :
    (eval exTree Φ).steps.length = 1 ∧ (eval exTree Φ).custody = [.j] := by
  obtain ⟨h1, h2, -⟩ := fault_keeps_unentered (some .F) (some .D) Φ h
  exact ⟨by simp [exTree, h1], h2⟩

/-- A tree that returns after `i.F` keeps `j` unentered, at every interpretation. -/
theorem early_return_keeps_j (Φ : Interp) :
    (eval (.enterF .i none none) Φ).custody = [.j] ∧
      (eval (.enterF .i none none) Φ).steps.length = 1 := by
  obtain ⟨iF, iD, jF, jD⟩ := Φ
  cases iF with
  | normal b => cases b <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-! ## Unrequested answers -/

/-- Every step of the prefix stays in the play of a return. -/
theorem enterA_sub (s : List Step) (x : Ident) (o : Op) (a : Ans) (k : Rep → List Step → Play)
    (hk : ∀ y s', ∀ e ∈ s', e ∈ (k y s').steps) :
    (∀ e ∈ s, e ∈ (enterA s x o a k).steps) ∧ ⟨x, o, a⟩ ∈ (enterA s x o a k).steps := by
  cases a <;> simp only [enterA] <;>
    first
    | exact ⟨fun e he => hk _ _ e (List.mem_append_left _ he),
        hk _ _ _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
    | exact ⟨fun e he => List.mem_append_left _ he, List.mem_append_right _
        (List.mem_singleton_self _)⟩

theorem second_sub (Φ : Interp) (x : Ident) (k : Option Op) (s : List Step) :
    ∀ e ∈ s, e ∈ (second Φ x k s).steps := by
  cases k with
  | none => exact fun e he => he
  | some o => exact (enterA_sub s x.other o _ _ fun _ _ _ he => he).1

/-- After a normal answer the play is the play of the continuation. -/
theorem enterA_normal {s : List Step} {x : Ident} {o : Op} {a : Ans} {y : Rep}
    (k : Rep → List Step → Play) (h : a = .normal y) :
    enterA s x o a k = k y (s ++ [⟨x, o, a⟩]) := by
  subst h
  rfl

/-- An entry depends on the interpretation only through its selected answer and the
continuation at the actual reply. -/
theorem enterA_congr (s : List Step) (x : Ident) (o : Op) (a : Ans)
    {k k' : Rep → List Step → Play}
    (hk : ∀ y, a = .normal y → k' y (s ++ [⟨x, o, a⟩]) = k y (s ++ [⟨x, o, a⟩])) :
    enterA s x o a k' = enterA s x o a k := by
  cases a with
  | normal y => exact hk y rfl
  | _ => rfl

theorem second_congr (Φ Φ' : Interp) (x : Ident) (k : Option Op) (s : List Step)
    (h : ∀ e ∈ (second Φ x k s).steps, Φ'.get e.who e.op = Φ.get e.who e.op) :
    second Φ' x k s = second Φ x k s := by
  cases k with
  | none => rfl
  | some o =>
    have he := h _ (enterA_sub s x.other o _ _ fun _ _ _ he => he).2
    simp only [second] at he ⊢
    rw [he]

/-- unselected-answer control: two interpretations that agree on every requested answer
give the same play, for every tree. -/
theorem unselected_invariant (t : Tree) (Φ Φ' : Interp)
    (h : ∀ e ∈ (eval t Φ).steps, Φ'.get e.who e.op = Φ.get e.who e.op) :
    eval t Φ' = eval t Φ := by
  cases t with
  | ret => rfl
  | enterF x kt kf =>
    have hs := enterA_sub [] x .F (Φ.get x .F) _ fun y s' => second_sub Φ x (branch kt kf y) s'
    have h1 := h _ hs.2
    simp only [eval] at h ⊢
    rw [h1]
    refine enterA_congr _ _ _ _ fun y hy => second_congr Φ Φ' x _ _ fun e he => h e ?_
    rw [enterA_normal _ hy]
    exact he
  | enterD x k =>
    have hs := enterA_sub [] x .D (Φ.get x .D) _ fun _ s' => second_sub Φ x k s'
    have h1 := h _ hs.2
    simp only [eval] at h ⊢
    rw [h1]
    refine enterA_congr _ _ _ _ fun y hy => second_congr Φ Φ' x _ _ fun e he => h e ?_
    rw [enterA_normal _ hy]
    exact he

/-- A legal play: at most two entries, and no identity entered twice. -/
def Legal (p : Play) : Prop := p.steps.length ≤ 2 ∧ (p.steps.map Step.who).Nodup

instance (p : Play) : Decidable (Legal p) := by unfold Legal; infer_instance

/-- The follow-ups. -/
def follows : List (Option Op) := [none, some .F, some .D]

/-- The 25 view trees. -/
def allTrees : List Tree :=
  .ret :: ([Ident.i, Ident.j].flatMap fun x =>
    (follows.flatMap fun kt => follows.map fun kf => Tree.enterF x kt kf) ++
      follows.map fun k => Tree.enterD x k)

theorem mem_follows (k : Option Op) : k ∈ follows := by
  rcases k with _ | _ | _ <;> decide

theorem mem_allTrees (t : Tree) : t ∈ allTrees := by
  rcases t with _ | ⟨x, kt, kf⟩ | ⟨x, k⟩
  · decide
  · cases x <;> rcases kt with _ | _ | _ <;> rcases kf with _ | _ | _ <;> decide
  · cases x <;> rcases k with _ | _ | _ <;> decide

theorem allTrees_length : allTrees.length = 25 := by decide

theorem other_ne (x : Ident) : x ≠ x.other := by
  cases x <;> decide

/-- A follow-up after one entry at `x` gives a legal play. -/
theorem second_legal (Φ : Interp) (x : Ident) (k : Option Op) (e : Step) (he : e.who = x) :
    Legal (second Φ x k [e]) := by
  cases k with
  | none => simp [second, retPlay, Legal]
  | some o =>
    simp only [second]
    cases Φ.get x.other o <;> simp [enterA, retPlay, Legal, he, other_ne x]

/-- Every play is legal: at most two entries, and no identity entered twice. -/
theorem eval_legal (t : Tree) (Φ : Interp) : Legal (eval t Φ) := by
  cases t with
  | ret => simp [eval, retPlay, Legal]
  | enterF x kt kf =>
    simp only [eval]
    cases Φ.get x .F with
    | normal y => exact second_legal Φ x _ _ rfl
    | _ => simp [enterA, Legal]
  | enterD x k =>
    simp only [eval]
    cases Φ.get x .D with
    | normal y => exact second_legal Φ x _ _ rfl
    | _ => simp [enterA, Legal]

/-! ## The W family -/

/-- The interpretation where the unseen `j.D` refuses. -/
def ΦR : Interp := ⟨.normal true, .normal, .normal false, .refuse⟩

/-- The interpretation where the unseen `j.D` diverges. -/
def ΦV : Interp := ⟨.normal true, .normal, .normal false, .diverge⟩

/-- The W family: enter `i.F`; on `true` enter `j.F` if the unseen `j.D` refuses, else `j.D`. -/
def bad (Φ : Interp) : Play :=
  eval (.enterF .i (some (if Φ.jD = .refuse then .F else .D)) none) Φ

/-- Each run of the W family is the run of some tree. -/
theorem bad_pointwise (Φ : Interp) : ∃ t : Tree, eval t Φ = bad Φ := ⟨_, rfl⟩

/-- The two runs share the first entry `i.F = true` and differ at the second request. -/
theorem bad_prefix : (bad ΦR).steps.head? = (bad ΦV).steps.head? ∧
    ((bad ΦR).steps.map fun e => (e.who, e.op)) = [(.i, .F), (.j, .F)] ∧
    ((bad ΦV).steps.map fun e => (e.who, e.op)) = [(.i, .F), (.j, .D)] := by
  decide

/-- pointwise failure: no tree realizes the two runs of the W family. -/
theorem bad_not_uniform : ¬ ∃ t : Tree, eval t ΦR = bad ΦR ∧ eval t ΦV = bad ΦV := by
  rintro ⟨t, h⟩
  have key : ∀ t ∈ allTrees, ¬ (eval t ΦR = bad ΦR ∧ eval t ΦV = bad ΦV) := by decide
  exact key t (mem_allTrees t) h

/-- No tree realizes the W family. So `∀ Φ, ∃ t` does not give `∃ t, ∀ Φ`. -/
theorem bad_not_uniform_all : ¬ ∃ t : Tree, ∀ Φ, eval t Φ = bad Φ :=
  fun ⟨t, ht⟩ => bad_not_uniform ⟨t, ht ΦR, ht ΦV⟩

/-! ## Order of entries -/

/-- Enter `i.F`, then on `true` enter `j.F`; return the replies. -/
def ijTree : Tree := .enterF .i (some .F) none

/-- Enter `j.F`, then on `true` enter `i.F`; return the replies. -/
def jiTree : Tree := .enterF .j (some .F) none

/-- All replies `true` and unit. -/
def allTrue : Interp := ⟨.normal true, .normal, .normal true, .normal⟩

/-- `i.F` refuses and `j.F` diverges. -/
def ΦSep : Interp := ⟨.refuse, .normal, .diverge, .normal⟩

/-- line 284: the two orders have the same public answer on all-true replies and
different plays; their public families differ at `ΦSep`. -/
theorem order_pin :
    forget (eval ijTree allTrue) = forget (eval jiTree allTrue) ∧
      conj (forget (eval ijTree allTrue)) = conj (forget (eval jiTree allTrue)) ∧
      eval ijTree allTrue ≠ eval jiTree allTrue ∧
      conj (forget (eval ijTree ΦSep)) = .refuse ∧ conj (forget (eval jiTree ΦSep)) = .diverge := by
  decide

/-! ## Finite counts -/

/-- The force answers. -/
def ansFs : List AnsF := [.normal true, .normal false, .refuse, .fault, .diverge]

/-- The discard answers. -/
def ansDs : List AnsD := [.normal, .refuse, .fault, .diverge]

/-- The 400 interpretations. -/
def allInterps : List Interp :=
  ansFs.flatMap fun a => ansDs.flatMap fun b => ansFs.flatMap fun c => ansDs.map fun d =>
    ⟨a, b, c, d⟩

theorem mem_ansFs (a : AnsF) : a ∈ ansFs := by
  rcases a with (_ | _) | _ | _ | _ <;> decide

theorem mem_ansDs (a : AnsD) : a ∈ ansDs := by
  rcases a with _ | _ | _ | _ <;> decide

theorem mem_allInterps (Φ : Interp) : Φ ∈ allInterps := by
  obtain ⟨a, b, c, d⟩ := Φ
  simp only [allInterps, List.mem_flatMap, List.mem_map]
  exact ⟨a, mem_ansFs a, b, mem_ansDs b, c, mem_ansFs c, d, mem_ansDs d, rfl⟩

theorem allInterps_length : allInterps.length = 400 := by decide +kernel

theorem allInterps_nodup : allInterps.Nodup := by decide +kernel

theorem allTrees_nodup : allTrees.Nodup := by decide

/-- The two order families differ publicly, after the client map, on 192 of 400
interpretations. -/
theorem order_count :
    (allInterps.filter fun Φ =>
      conj (forget (eval ijTree Φ)) ≠ conj (forget (eval jiTree Φ))).length = 192 := by
  decide +kernel

end Minerva.Affect.TrajectoryTwoPort

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Ident' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Ident

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Ident.other' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Ident.other

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Op' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Op

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Rep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Rep

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Ans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Ans

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsF.toAns' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsF.toAns

/-- info: 'Minerva.Affect.TrajectoryTwoPort.AnsD.toAns' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.AnsD.toAns

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Interp.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Interp.get

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Tree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Tree

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Step

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Exit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Exit

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Play' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Play

/-- info: 'Minerva.Affect.TrajectoryTwoPort.unentered' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.unentered

/-- info: 'Minerva.Affect.TrajectoryTwoPort.replies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.replies

/-- info: 'Minerva.Affect.TrajectoryTwoPort.retPlay' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.retPlay

/-- info: 'Minerva.Affect.TrajectoryTwoPort.enterA' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.enterA

/-- info: 'Minerva.Affect.TrajectoryTwoPort.second' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.second

/-- info: 'Minerva.Affect.TrajectoryTwoPort.branch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.branch

/-- info: 'Minerva.Affect.TrajectoryTwoPort.eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.eval

/-- info: 'Minerva.Affect.TrajectoryTwoPort.forget' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.forget

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Pub' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Pub

/-- info: 'Minerva.Affect.TrajectoryTwoPort.conj' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.conj

/-- info: 'Minerva.Affect.TrajectoryTwoPort.exTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.exTree

/-- info: 'Minerva.Affect.TrajectoryTwoPort.example_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.example_true

/-- info: 'Minerva.Affect.TrajectoryTwoPort.example_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.example_false

/-- info: 'Minerva.Affect.TrajectoryTwoPort.example_jD_unselected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.example_jD_unselected

/-- info: 'Minerva.Affect.TrajectoryTwoPort.fault_keeps_unentered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.fault_keeps_unentered

/-- info: 'Minerva.Affect.TrajectoryTwoPort.example_fault' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.example_fault

/-- info: 'Minerva.Affect.TrajectoryTwoPort.early_return_keeps_j' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.early_return_keeps_j

/-- info: 'Minerva.Affect.TrajectoryTwoPort.enterA_sub' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.enterA_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPort.second_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.second_sub

/-- info: 'Minerva.Affect.TrajectoryTwoPort.enterA_normal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.enterA_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.enterA_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.enterA_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPort.second_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.second_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPort.unselected_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.unselected_invariant

/-- info: 'Minerva.Affect.TrajectoryTwoPort.Legal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.Legal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.follows' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.follows

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allTrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allTrees

/-- info: 'Minerva.Affect.TrajectoryTwoPort.mem_follows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.mem_follows

/-- info: 'Minerva.Affect.TrajectoryTwoPort.mem_allTrees' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.mem_allTrees

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allTrees_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allTrees_length

/-- info: 'Minerva.Affect.TrajectoryTwoPort.other_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.other_ne

/-- info: 'Minerva.Affect.TrajectoryTwoPort.second_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.second_legal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.eval_legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.eval_legal

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ΦR' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ΦR

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ΦV' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ΦV

/-- info: 'Minerva.Affect.TrajectoryTwoPort.bad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.bad

/-- info: 'Minerva.Affect.TrajectoryTwoPort.bad_pointwise' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.bad_pointwise

/-- info: 'Minerva.Affect.TrajectoryTwoPort.bad_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.bad_prefix

/-- info: 'Minerva.Affect.TrajectoryTwoPort.bad_not_uniform' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.bad_not_uniform

/-- info: 'Minerva.Affect.TrajectoryTwoPort.bad_not_uniform_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.bad_not_uniform_all

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ijTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ijTree

/-- info: 'Minerva.Affect.TrajectoryTwoPort.jiTree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.jiTree

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allTrue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allTrue

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ΦSep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ΦSep

/-- info: 'Minerva.Affect.TrajectoryTwoPort.order_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.order_pin

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ansFs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ansFs

/-- info: 'Minerva.Affect.TrajectoryTwoPort.ansDs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.ansDs

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allInterps' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allInterps

/-- info: 'Minerva.Affect.TrajectoryTwoPort.mem_ansFs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.mem_ansFs

/-- info: 'Minerva.Affect.TrajectoryTwoPort.mem_ansDs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.mem_ansDs

/-- info: 'Minerva.Affect.TrajectoryTwoPort.mem_allInterps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.mem_allInterps

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allInterps_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allInterps_length

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allInterps_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allInterps_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPort.allTrees_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.allTrees_nodup

/-- info: 'Minerva.Affect.TrajectoryTwoPort.order_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPort.order_count

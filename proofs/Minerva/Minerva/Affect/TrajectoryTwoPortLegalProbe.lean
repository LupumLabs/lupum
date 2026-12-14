import Minerva.Affect.TrajectoryTwoPortCapture

/-!
# Owner-coded legal probes over arbitrary captures: model and soundness

This module states the general interface (report lines 53-207) in the
symbol-parametric form (report lines 199-261). The answer object is the
landed `T` of `Minerva.Affect.Trajectory`; the evaluator uses the steps of
`Minerva.Affect.TrajectoryTwoPortCapture`.

* `Iface`: a signature, a frame-stable fault policy, a type `V` of valuations with captures
  (`cap`, a landed `Val`) and a root view (`root : V → Z`), a request type `Req x` per owner (a
  request is a side and an argument), a payload family `Pay ν x q` per coordinate, and a
  delivered datum `dat` of each normal payload (reply, observation and slot transition). The
  payload can carry hidden support data that `dat` forgets. The root view is a function of the
  valuation and the datum is a function of the coordinate and the response: both premises of
 gap G1 are structural.
* `Table ν`: one body per coordinate, an element of `T` at the capture of its owner (entry
  locality). A legal domain is a set `I ν` of tables; it need not be a product. `legalOf` gives
  the two layers of report lines 102-106: a local relation on bodies and a global relation on
  tables.
* `Plan`, `Source`: the syntactic grammar of bridge B1 (report lines 110-125) in normal form. A
  source is a root table over `Z`. A plan returns, or requests a coordinate `x.q` and then, per
  delivered datum, returns or requests one coordinate of the other owner and returns. At most
  two entries and no re-entry hold by the type.
* `enterG`, `closeG`, `exec`: the evaluator. `enterG` is `enter` of the capture model with the
  disjointness of the residual passed on (`enterG_eq_enter`); `closeG` is `close` with a free
  packet type (`closeG_eq_close`). `interpret t ν Φ` runs the plan of the root view of `ν`.
* `assemble ν L Φ`: the literal cut (report lines 228-238) along a schedule. It carries
  words, residuals, payloads and stranded sets: `assemble_first` (a first abnormal response) and
  `assemble_second` (a normal response, then a second body: the words concatenate, the first
  residual is a frame, and the stranded set is that of the second body).
* `Marks`: a finite alphabet `Sym` read by an injective map to the abnormal constructors, a code
  `code x : Req x → Fin (r x) → Sym` per owner with `0 < r x`, a separate order pair `ord`, and
  the marker body `body ν x q a`: the legal abnormal response of the provider with tag `a`, with
  any word and any stranded set that the policy admits (register Q168). `mark x k s` replaces
  each coordinate of `x` by its marker for column `k` and keeps the other owner. `orderRow`
  puts `ord i` on each `i` coordinate and `ord j` on each `j` coordinate.
* `Dec c ν s L`: the decoder (report lines 220-224). `dec_congr`: it reads only the constructor
  tags of `c` on the marker rows and the order row. `dec_unique`: it is a partial function.
* `LegalProbe`: LP1 to LP5 (TP1 to TP5), with LP4 across valuations. `Completes ν Φ s` is the
  normal-completion relation (the landed `completions` at the corner). `HComp`, `HCode` and
  `HOrd` are the domain hypotheses.
* Lemmas. `dec_exec` (report Lemmas 1 and 2: each plan decodes to its run on each all-normal
  row), `exec_eq_assemble` (report Lemma 3: agreement at the head datum keeps the run to the
  cut). `local_sound`: if each normal base has a plan that realizes the family on the rows it
  completes, LP1, LP2, LP3 and LP5 hold; LP4 is the gluing condition. `legalProbe_of_source`:
  soundness, without normal completion. The proofs read no property of divergence and use no
  tag automorphism, bottom element or error order.

Non-claims. No composition (N4), no renewed owners (R1), no completion-free relation CF in
general, no judgment on `Cmd`, no Rust. The width `max 1 ⌈log_m n⌉` is not mechanized: the
statements hold for every injective code of positive width. The grammar is syntactic; the
semantic `Adm` is not used.
-/

namespace Minerva.Affect.TrajectoryTwoPortLegalProbe

open Minerva.Affect.OwnedOnce
open Minerva.Affect.Trajectory
open Minerva.Affect.TrajectoryTwoPort
open Minerva.Affect.TrajectoryTwoPortCapture

variable {L : Type} [DecidableEq L]

/-! ## The interface -/

/-- The interface of the general theorem. -/
structure Iface (L : Type) [DecidableEq L] where
  /-- The licensed primitives. -/
  S : Sig L
  /-- The fault policy. -/
  P : FaultPolicy L
  hP : FrameStable P
  /-- The valuations. -/
  V : Type
  /-- The captures of a valuation. -/
  cap : V → Val L
  /-- The root views. -/
  Z : Type
  /-- The root view of a valuation. -/
  root : V → Z
  /-- The requests of an owner: a side and an argument. -/
  Req : Ident → Type
  /-- The payload family of a coordinate. -/
  Pay : V → (x : Ident) → Req x → Fam L
  /-- The delivered data. -/
  D : Type
  /-- The delivered datum of a normal payload. -/
  dat : ∀ {ν : V} {x : Ident} {q : Req x} {K : Finset L}, Pay ν x q K → D

variable (ι : Iface L)

/-- A body at a coordinate: an element of `T` at the capture of its owner. -/
abbrev Body (ν : ι.V) (x : Ident) (q : ι.Req x) : Type :=
  T ι.S ι.P (ι.Pay ν x q) ((ι.cap ν).K x)

/-- A table: one body per coordinate. -/
abbrev Table (ν : ι.V) : Type := (x : Ident) → (q : ι.Req x) → Body ι ν x q

/-- A normal response in the packet: its coordinate, residual and literal payload. -/
structure Got (ν : ι.V) : Type where
  who : Ident
  req : ι.Req who
  res : Finset L
  pay : ι.Pay ν who req res

/-- The canonical packet: the normal responses in request order and the unentered owners. -/
structure Pack (ν : ι.V) : Type where
  got : List (Got ι ν)
  susp : List Ident

/-- The completed answer at a valuation. -/
abbrev Answer (ν : ι.V) : Type := T ι.S ι.P (fun _ => Pack ι ν) (ι.cap ν).H

/-- A family of completed answers. It is total on tables; the theorems read it on legal tables
only. -/
abbrev Family : Type := (ν : ι.V) → Table ι ν → Answer ι ν

/-! ## Constructor tags and delivered data -/

/-- The constructor of an answer. -/
inductive Kind
  | normal
  | refuse
  | fault
  | diverge
  deriving DecidableEq

/-- The constructor of an element of `T`. -/
def kindOf {S : Sig L} {P : FaultPolicy L} {Y : Fam L} {H : Finset L} : T S P Y H → Kind
  | .normal .. => .normal
  | .refuse .. => .refuse
  | .fault .. => .fault
  | .diverge .. => .diverge

/-- The delivered datum of a body; `none` at an abnormal body. -/
def datOf {ν : ι.V} {x : Ident} {q : ι.Req x} : Body ι ν x q → Option ι.D
  | .normal _ _ y => some (ι.dat y)
  | _ => none

/-- A body with a datum is normal. -/
theorem kindOf_of_datOf {ν : ι.V} {x : Ident} {q : ι.Req x} {b : Body ι ν x q} {d : ι.D}
    (h : datOf ι b = some d) : kindOf b = .normal := by
  cases b <;> first | rfl | cases h

section Kinds

variable {S : Sig L} {P : FaultPolicy L} {Y : Fam L}

/-- A recast keeps the constructor. -/
theorem kindOf_recast {H H' : Finset L} (h : H = H') (t : T S P Y H) :
    kindOf (T.recast h t) = kindOf t := by
  subst h
  rfl

/-- A path prefix keeps the constructor. -/
theorem kindOf_after {H K : Finset L} (τ : Path S H K) (t : T S P Y K) :
    kindOf (t.after τ) = kindOf t := by
  cases t <;> rfl

end Kinds

/-! ## The evaluator -/

section Steps

variable {S : Sig L} {P : FaultPolicy L} {ν : Val L}

/-- The first entry at `x`: `enter` of the capture model, with the disjointness of the residual
and the other capture passed to the follow-up. -/
def enterG (hP : FrameStable P) {Y Z : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (k : ∀ K, Disjoint K (ν.K x.other) → Y K → T S P Z (K ∪ ν.K x.other)) : T S P Z ν.H :=
  T.recast (ν.joint x)
    ((T.frame hP b (ν.disj x) (Y := Exact (ν.K x.other)) ⟨rfl⟩).bind
      fun K (p : tensor₀ Y (Exact (ν.K x.other)) K) =>
        T.recast (by have h := p.1.union; rw [p.2.2.down] at h; exact h)
          (k p.1.left (by have h := p.1.disjoint; rw [p.2.2.down] at h; exact h) p.2.1))

/-- The second entry at `x` after a first residual `G`: `close` of the capture model with a free
packet type. -/
def closeG (hP : FrameStable P) {Y : Fam L} {W : Type} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → W) :
    T S P (fun _ => W) (G ∪ ν.K x) :=
  T.recast (Finset.union_comm _ _)
    ((T.frame hP b hd (Y := Exact G) ⟨rfl⟩).map fun _ p => f _ p.2.1)

/-- `enterG` is the landed `enter` when the follow-up ignores the disjointness. -/
theorem enterG_eq_enter (hP : FrameStable P) {Y Z : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (k : ∀ K, Y K → T S P Z (K ∪ ν.K x.other)) :
    enterG hP x b (fun K _ y => k K y) = enter hP x b k :=
  rfl

/-- `closeG` is the landed `close` at the packet of the capture model. -/
theorem closeG_eq_close (hP : FrameStable P) {Y : Fam L} {Bun : Fam L} (x : Ident)
    {G : Finset L} (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → Pk Bun ν) :
    closeG hP x hd b f = close hP x hd b f :=
  rfl

/-- A normal first body: the follow-up runs after the lifted path. -/
theorem enterG_normal (hP : FrameStable P) {Y Z : Fam L} (x : Ident) {K : Finset L}
    (τ : Path S (ν.K x) K) (y : Y K) (h : Disjoint K (ν.K x.other))
    (k : ∀ K, Disjoint K (ν.K x.other) → Y K → T S P Z (K ∪ ν.K x.other)) :
    enterG hP x (.normal K τ y) k = T.recast (ν.joint x) ((k K h y).after (τ.lift (ν.disj x))) :=
  rfl

/-- An abnormal first body fixes the answer; the follow-up is not read. -/
theorem enterG_abn (hP : FrameStable P) {Y Z : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (hb : kindOf b ≠ .normal)
    (k k' : ∀ K, Disjoint K (ν.K x.other) → Y K → T S P Z (K ∪ ν.K x.other)) :
    enterG hP x b k = enterG hP x b k' := by
  cases b with
  | normal => exact absurd rfl hb
  | _ => rfl

/-- An abnormal first body gives its constructor to the answer. -/
theorem kindOf_enterG_abn (hP : FrameStable P) {Y Z : Fam L} (x : Ident) (b : T S P Y (ν.K x))
    (hb : kindOf b ≠ .normal)
    (k : ∀ K, Disjoint K (ν.K x.other) → Y K → T S P Z (K ∪ ν.K x.other)) :
    kindOf (enterG hP x b k) = kindOf b := by
  cases b with
  | normal => exact absurd rfl hb
  | _ => simp only [enterG, T.frame, T.bind, kindOf_recast]; rfl

/-- A second entry keeps the constructor of its body. -/
theorem kindOf_closeG (hP : FrameStable P) {Y : Fam L} {W : Type} (x : Ident) {G : Finset L}
    (hd : Disjoint (ν.K x) G) (b : T S P Y (ν.K x)) (f : ∀ K, Y K → W) :
    kindOf (closeG hP x hd b f) = kindOf b := by
  rw [closeG, kindOf_recast]
  cases b <;> rfl

end Steps

/-- A plan of the grammar (report lines 112-119, bridge B1): return, or request `x.q` and then,
per delivered datum, return (`none`) or request one coordinate of the other owner and return. -/
inductive Plan
  | ret
  | req (x : Ident) (q : ι.Req x) (k : ι.D → Option (ι.Req x.other))

/-- A source: one plan per root view, a finite root table when `Z`, `D` and the requests are
finite. -/
abbrev Source : Type := ι.Z → Plan ι

/-- A schedule: the decoded request list, of length zero, one or two, with distinct owners. -/
inductive Sched
  | stop
  | one (x : Ident) (q : ι.Req x) (k : Option (ι.Req x.other))

/-- The plan that follows a schedule whatever the delivered datum. -/
def Sched.plan : Sched ι → Plan ι
  | .stop => .ret
  | .one x q k => .req x q fun _ => k

/-- The first request of a schedule. -/
def Sched.head : Sched ι → Option (Σ x, ι.Req x)
  | .stop => none
  | .one x q _ => some ⟨x, q⟩

/-- The follow-up after a normal first entry at `x.q` with residual `K` and packet `acc`. -/
def stage (ν : ι.V) (Φ : Table ι ν) (x : Ident) (K : Finset L)
    (hK : Disjoint K ((ι.cap ν).K x.other)) (acc : List (Got ι ν)) :
    Option (ι.Req x.other) → T ι.S ι.P (fun _ => Pack ι ν) (K ∪ (ι.cap ν).K x.other)
  | none => T.pure ⟨acc, [x.other]⟩
  | some q => closeG ι.hP x.other hK.symm (Φ x.other q) fun K' y =>
      ⟨acc ++ [⟨x.other, q, K', y⟩], []⟩

/-- The literal completed answer of a plan on a table. -/
def exec (ν : ι.V) (Φ : Table ι ν) : Plan ι → Answer ι ν
  | .ret => T.pure ⟨[], [.i, .j]⟩
  | .req x q g => enterG ι.hP x (Φ x q) fun K hK y =>
      stage ι ν Φ x K hK [⟨x, q, K, y⟩] (g (ι.dat y))

/-- The canonical literal cut (report lines 228-238) along a schedule. -/
def assemble (ν : ι.V) (L : Sched ι) (Φ : Table ι ν) : Answer ι ν := exec ι ν Φ L.plan

/-- The completed answer of a source. -/
def interpret (t : Source ι) (ν : ι.V) (Φ : Table ι ν) : Answer ι ν := exec ι ν Φ (t (ι.root ν))

/-- The run of a plan on a table: its first request and the follow-up at the datum there. -/
def runOf {μ : ι.V} : Plan ι → Table ι μ → Sched ι
  | .ret, _ => .stop
  | .req x q g, s => .one x q ((datOf ι (s x q)).bind g)

/-- A table `Φ` agrees with a table `s` at the head of a plan: each datum of `Φ` there is the
datum of `s` there. -/
def HeadAgree {ν μ : ι.V} (Φ : Table ι ν) (s : Table ι μ) : Plan ι → Prop
  | .ret => True
  | .req x q _ => ∀ d, datOf ι (Φ x q) = some d → datOf ι (s x q) = some d

/-! ## The cut algebra -/

theorem kindOf_exec_ret (ν : ι.V) (Φ : Table ι ν) : kindOf (exec ι ν Φ .ret) = .normal := rfl

/-- An abnormal first response fixes the constructor. -/
theorem kindOf_exec_abn (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (g : ι.D → Option (ι.Req x.other)) (h : kindOf (Φ x q) ≠ .normal) :
    kindOf (exec ι ν Φ (.req x q g)) = kindOf (Φ x q) := by
  simp only [exec]
  exact kindOf_enterG_abn ι.hP x _ h _

/-- A normal first response: the constructor is normal after a return and the constructor of the
second body after a second request. -/
theorem kindOf_exec_normal (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (g : ι.D → Option (ι.Req x.other)) {K : Finset L} (τ : Path ι.S ((ι.cap ν).K x) K)
    (y : ι.Pay ν x q K) (h : Φ x q = .normal K τ y) :
    kindOf (exec ι ν Φ (.req x q g)) = match g (ι.dat y) with
      | none => .normal
      | some q' => kindOf (Φ x.other q') := by
  have hK : Disjoint K ((ι.cap ν).K x.other) :=
    Finset.disjoint_of_subset_left (Sig.run_sub ι.S τ.2) ((ι.cap ν).disj x)
  simp only [exec, h]
  rw [enterG_normal ι.hP x τ y hK, kindOf_recast, kindOf_after]
  cases g (ι.dat y) with
  | none => rfl
  | some q' => simp only [stage]; exact kindOf_closeG ι.hP x.other _ _ _

/-- An all-normal table gives a normal answer for every plan. -/
theorem kindOf_exec_of_normal (ν : ι.V) (s : Table ι ν)
    (hs : ∀ x q, kindOf (s x q) = .normal) (p : Plan ι) : kindOf (exec ι ν s p) = .normal := by
  cases p with
  | ret => rfl
  | req x q g =>
    have h := hs x q
    generalize hb : s x q = b at h
    cases b with
    | normal K τ y =>
      rw [kindOf_exec_normal ι ν s x q g τ y hb]
      cases g (ι.dat y) with
      | none => rfl
      | some q' => exact hs _ _
    | _ => cases h

/-- Report Lemma 3 at one plan: the follow-up is read only at the delivered datum of the
head. -/
theorem exec_req_congr (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (g g' : ι.D → Option (ι.Req x.other)) (h : ∀ d, datOf ι (Φ x q) = some d → g d = g' d) :
    exec ι ν Φ (.req x q g) = exec ι ν Φ (.req x q g') := by
  simp only [exec]
  generalize Φ x q = b at h
  cases b with
  | normal K τ y =>
    have hK : Disjoint K ((ι.cap ν).K x.other) :=
      Finset.disjoint_of_subset_left (Sig.run_sub ι.S τ.2) ((ι.cap ν).disj x)
    rw [enterG_normal ι.hP x τ y hK, enterG_normal ι.hP x τ y hK, h (ι.dat y) rfl]
  | _ => rfl

/-- Report Lemma 3 (completion keeps the run to the cut), in head-datum form: if `Φ` agrees
with `s` at the head of `p`, the answer of `p` at `Φ` is the cut at `Φ` along the run of `p` at
`s`. -/
theorem exec_eq_assemble {ν μ : ι.V} (Φ : Table ι ν) (s : Table ι μ) (p : Plan ι)
    (h : HeadAgree ι Φ s p) : exec ι ν Φ p = assemble ι ν (runOf ι p s) Φ := by
  cases p with
  | ret => rfl
  | req x q g =>
    refine exec_req_congr ι ν Φ x q _ _ fun d hd => ?_
    simp only [h d hd, Option.bind_some]

/-- Each table agrees with itself at each head. -/
theorem headAgree_refl {ν : ι.V} (Φ : Table ι ν) (p : Plan ι) : HeadAgree ι Φ Φ p := by
  cases p with
  | ret => trivial
  | req => exact fun _ h => h

/-- A first abnormal response: the cut keeps its word and stranded set, and the other capture
joins the residual. -/
theorem assemble_first (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (k : Option (ι.Req x.other)) (h : kindOf (Φ x q) ≠ .normal) :
    (assemble ι ν (.one x q k) Φ).path = (Φ x q).path ∧
      (assemble ι ν (.one x q k) Φ).stranded = (Φ x q).stranded ∧
      (assemble ι ν (.one x q k) Φ).residual = (Φ x q).residual ∪ (ι.cap ν).K x.other ∧
      kindOf (assemble ι ν (.one x q k) Φ) = kindOf (Φ x q) := by
  simp only [assemble, Sched.plan, exec]
  generalize Φ x q = b at h ⊢
  cases b with
  | normal => exact absurd rfl h
  | _ =>
    simp only [enterG, T.frame, T.bind, path_recast, residual_recast, stranded_recast,
      kindOf_recast]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A normal first response and a second request (report section 2.2): the word is the first
word followed by the second, the residual is the second residual with the first as a frame,
and the stranded set and the constructor are those of the second body. -/
theorem assemble_second (ν : ι.V) (Φ : Table ι ν) (x : Ident) (q : ι.Req x)
    (q' : ι.Req x.other) {K : Finset L} (τ : Path ι.S ((ι.cap ν).K x) K) (y : ι.Pay ν x q K)
    (h : Φ x q = .normal K τ y) :
    (assemble ι ν (.one x q (some q')) Φ).path = τ.1 ++ (Φ x.other q').path ∧
      (assemble ι ν (.one x q (some q')) Φ).stranded = (Φ x.other q').stranded ∧
      (assemble ι ν (.one x q (some q')) Φ).residual = (Φ x.other q').residual ∪ K ∧
      kindOf (assemble ι ν (.one x q (some q')) Φ) = kindOf (Φ x.other q') := by
  have hK : Disjoint K ((ι.cap ν).K x.other) :=
    Finset.disjoint_of_subset_left (Sig.run_sub ι.S τ.2) ((ι.cap ν).disj x)
  simp only [assemble, Sched.plan, exec, h]
  rw [enterG_normal ι.hP x τ y hK, path_recast, residual_recast, stranded_recast, kindOf_recast,
    path_after, residual_after, stranded_after, kindOf_after]
  simp only [stage, closeG, path_recast, residual_recast, stranded_recast, kindOf_recast]
  generalize Φ x.other q' = b
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Markers, the order row and the decoder -/

/-- Diagnostic symbols and marker bodies. -/
structure Marks where
  /-- The alphabet. -/
  Sym : Type
  /-- The constructor that a symbol shows. -/
  kind : Sym → Kind
  kind_inj : Function.Injective kind
  kind_abn : ∀ a, kind a ≠ .normal
  /-- The number of code columns of an owner. -/
  r : Ident → ℕ
  r_pos : ∀ x, 0 < r x
  /-- The owner code. -/
  code : (x : Ident) → ι.Req x → Fin (r x) → Sym
  code_inj : ∀ x, Function.Injective (code x)
  /-- The order pair. -/
  ord : Ident → Sym
  ord_ne : ord .i ≠ ord .j
  /-- The marker body: the legal abnormal response with tag `a`, with any word and stranded
  set. -/
  body : (ν : ι.V) → (x : Ident) → (q : ι.Req x) → Sym → Body ι ν x q
  body_kind : ∀ ν x q a, kindOf (body ν x q a) = kind a

variable {ι} (M : Marks ι)

/-- The marker row of owner `x` and column `k` at `s`. -/
def mark {ν : ι.V} : (x : Ident) → Fin (M.r x) → Table ι ν → Table ι ν
  | .i, k, _, .i, q => M.body ν .i q (M.code .i q k)
  | .i, _, s, .j, q => s .j q
  | .j, _, s, .i, q => s .i q
  | .j, k, _, .j, q => M.body ν .j q (M.code .j q k)

/-- The order row. -/
def orderRow (ν : ι.V) : Table ι ν := fun x q => M.body ν x q (M.ord x)

/-- A marker row answers the marker body at each coordinate of its owner. -/
theorem mark_self {ν : ι.V} (x : Ident) (k : Fin (M.r x)) (s : Table ι ν) (q : ι.Req x) :
    mark M x k s x q = M.body ν x q (M.code x q k) := by
  cases x <;> rfl

/-- A marker row keeps the other owner literally. -/
theorem mark_other {ν : ι.V} (x : Ident) (k : Fin (M.r x.other)) (s : Table ι ν)
    (q : ι.Req x) : mark M x.other k s x q = s x q := by
  cases x <;> rfl

/-- A marker row keeps the other owner literally, in the form with `x.other` as the other owner. -/
theorem mark_keep {ν : ι.V} (x : Ident) (k : Fin (M.r x)) (s : Table ι ν)
    (q : ι.Req x.other) : mark M x k s x.other q = s x.other q := by
  cases x <;> rfl

/-- The tag vector of owner `x` at `s` decodes to `a`: all normal for `none`, the code of `q`
for `some q`. -/
def UsedAt (c : Family ι) (ν : ι.V) (s : Table ι ν) (x : Ident) : Option (ι.Req x) → Prop
  | none => ∀ k, kindOf (c ν (mark M x k s)) = .normal
  | some q => ∀ k, kindOf (c ν (mark M x k s)) = M.kind (M.code x q k)

/-- The decoder (report lines 220-224; lines 225-233): `c` decodes to `L` at `s`. It reads
only the constructor tags of `c` on the marker rows and, when both owners are used, the order
row. -/
def Dec (c : Family ι) (ν : ι.V) (s : Table ι ν) : Sched ι → Prop
  | .stop => UsedAt M c ν s .i none ∧ UsedAt M c ν s .j none
  | .one x q k => UsedAt M c ν s x (some q) ∧ UsedAt M c ν s x.other k ∧
      ∀ q', k = some q' → kindOf (c ν (orderRow M ν)) = M.kind (M.ord x)

/-- A tag vector decodes to at most one request: the code has a column, the tags are injective and
abnormal, and the code is injective. -/
theorem usedAt_unique {c : Family ι} {ν : ι.V} {s : Table ι ν} {x : Ident}
    {a b : Option (ι.Req x)} (ha : UsedAt M c ν s x a) (hb : UsedAt M c ν s x b) : a = b := by
  have k0 : Fin (M.r x) := ⟨0, M.r_pos x⟩
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some q => exact absurd ((ha k0).symm.trans (hb k0)) (M.kind_abn _).symm
  | some q =>
    cases b with
    | none => exact absurd ((hb k0).symm.trans (ha k0)) (M.kind_abn _).symm
    | some q' =>
      congr 1
      exact M.code_inj x (funext fun k => M.kind_inj ((ha k).symm.trans (hb k)))

/-- The decoder is a partial function. -/
theorem dec_unique {c : Family ι} {ν : ι.V} {s : Table ι ν} {L L' : Sched ι}
    (h : Dec M c ν s L) (h' : Dec M c ν s L') : L = L' := by
  cases L with
  | stop =>
    cases L' with
    | stop => rfl
    | one x q k =>
      cases x
      · exact absurd (usedAt_unique M h.1 h'.1) nofun
      · exact absurd (usedAt_unique M h.2 h'.1) nofun
  | one x q k =>
    cases L' with
    | stop =>
      cases x
      · exact absurd (usedAt_unique M h.1 h'.1) nofun
      · exact absurd (usedAt_unique M h.1 h'.2) nofun
    | one y q' k' =>
      cases x <;> cases y
      · cases usedAt_unique M h.1 h'.1
        cases usedAt_unique M h.2.1 h'.2.1
        rfl
      · have e1 := usedAt_unique M h.2.1 h'.1
        have e2 := usedAt_unique M h.1 h'.2.1
        subst e1 e2
        exact absurd (M.kind_inj ((h.2.2 q' rfl).symm.trans (h'.2.2 q rfl))) M.ord_ne
      · have e1 := usedAt_unique M h.2.1 h'.1
        have e2 := usedAt_unique M h.1 h'.2.1
        subst e1 e2
        exact absurd (M.kind_inj ((h'.2.2 q rfl).symm.trans (h.2.2 q' rfl))) M.ord_ne
      · cases usedAt_unique M h.1 h'.1
        cases usedAt_unique M h.2.1 h'.2.1
        rfl

/-- The decoding of one owner reads only the tags of its marker rows. -/
theorem usedAt_congr {c c' : Family ι} {ν : ι.V} {s : Table ι ν} {x : Ident}
    (h : ∀ k, kindOf (c ν (mark M x k s)) = kindOf (c' ν (mark M x k s)))
    (a : Option (ι.Req x)) : UsedAt M c ν s x a ↔ UsedAt M c' ν s x a := by
  cases a <;> simp only [UsedAt, h]

/-- The decoder reads tags only: two families with the same constructor tags on the marker rows
and the order row of `s` decode alike at `s`. Words, residuals and stranded sets are not
read. -/
theorem dec_congr {c c' : Family ι} {ν : ι.V} {s : Table ι ν}
    (h : ∀ x k, kindOf (c ν (mark M x k s)) = kindOf (c' ν (mark M x k s)))
    (ho : kindOf (c ν (orderRow M ν)) = kindOf (c' ν (orderRow M ν))) (L : Sched ι) :
    Dec M c ν s L ↔ Dec M c' ν s L := by
  cases L with
  | stop => simp only [Dec, usedAt_congr M (h _)]
  | one x q k => simp only [Dec, usedAt_congr M (h _), ho]

/-- Report Lemmas 1 and 2: on an all-normal row each plan decodes to its run. The proof uses
entry locality (a marker row keeps the other owner literally) and affinity (the second request
is of the other owner); it reads no property of a particular tag. -/
theorem dec_exec {c : Family ι} {ν : ι.V} (s : Table ι ν) (hs : ∀ x q, kindOf (s x q) = .normal)
    (p : Plan ι) (hc : ∀ Φ, c ν Φ = exec ι ν Φ p) : Dec M c ν s (runOf ι p s) := by
  cases p with
  | ret => exact ⟨fun _ => by rw [hc]; rfl, fun _ => by rw [hc]; rfl⟩
  | req x q g =>
    have hn := hs x q
    generalize hb : s x q = b at hn
    cases b with
    | normal K τ y =>
      have hrun : runOf ι (.req x q g) s = .one x q (g (ι.dat y)) := by
        simp only [runOf, hb, datOf, Option.bind_some]
      rw [hrun]
      refine ⟨fun k => ?_, ?_, fun q' _ => ?_⟩
      · rw [hc, kindOf_exec_abn _ _ _ _ _ _ (by rw [mark_self, M.body_kind]; exact M.kind_abn _),
          mark_self, M.body_kind]
      · cases hg : g (ι.dat y) with
        | none =>
          intro k
          rw [hc, kindOf_exec_normal ι ν _ x q g τ y (by rw [mark_other]; exact hb), hg]
        | some q' =>
          intro k
          rw [hc, kindOf_exec_normal ι ν _ x q g τ y (by rw [mark_other]; exact hb), hg]
          simp only [mark_self, M.body_kind]
      · rw [hc, kindOf_exec_abn _ _ _ _ _ _
          (by simp only [orderRow, M.body_kind]; exact M.kind_abn _)]
        simp only [orderRow, M.body_kind]
    | _ => cases hn

/-! ## Legal domains, completion and the predicate -/

variable (I : (ν : ι.V) → Set (Table ι ν))

/-- The all-normal legal tables (normal bases). -/
def Base (ν : ι.V) : Set (Table ι ν) := {s | s ∈ I ν ∧ ∀ x q, kindOf (s x q) = .normal}

/-- Normal completion (report lines 149-158): `s` is a normal base that equals `Φ` literally at
each normal coordinate of `Φ`. -/
def Completes (ν : ι.V) (Φ s : Table ι ν) : Prop :=
  s ∈ Base I ν ∧ ∀ x q, kindOf (Φ x q) = .normal → s x q = Φ x q

/-- The two layers of a legal domain (report lines 102-106): a local relation `Λ` on each body,
which constrains the word, the residual, the payload and the observation together with any
hidden support data, and a global relation `G` on whole tables. -/
def legalOf (Λ : ∀ ν x q, Body ι ν x q → Prop) (G : ∀ ν, Table ι ν → Prop) (ν : ι.V) :
    Set (Table ι ν) :=
  {Φ | (∀ x q, Λ ν x q (Φ x q)) ∧ G ν Φ}

/-- H-comp: each legal table has a normal completion. -/
def HComp : Prop := ∀ ν Φ, Φ ∈ I ν → ∃ s, Completes I ν Φ s

/-- H-code: each marker row of each normal base is legal. -/
def HCode : Prop := ∀ ν s x k, s ∈ Base I ν → mark M x k s ∈ I ν

/-- H-ord: the order row is legal at each valuation with a normal base. -/
def HOrd : Prop := ∀ ν s, s ∈ Base I ν → orderRow M ν ∈ I ν

/-- The two view equations of LP4 on two schedules: equal heads, and equal follow-ups when the
delivered datum at the common head agrees. -/
def ViewEq {ν μ : ι.V} (s : Table ι ν) (t : Table ι μ) (L L' : Sched ι) : Prop :=
  L.head = L'.head ∧ ∀ x q k k', L = .one x q k → L' = .one x q k' →
    datOf ι (s x q) = datOf ι (t x q) → k = k'

/-- LegalProbe TP1 to TP5 (report lines 240-268; lines 229-241). LP4 runs
across valuations with equal root views. -/
structure LegalProbe (c : Family ι) : Prop where
  lp1 : ∀ ν s, s ∈ Base I ν → kindOf (c ν s) = .normal
  lp2 : ∀ ν s, s ∈ Base I ν → ∃ L, Dec M c ν s L
  lp3 : ∀ ν s L, s ∈ Base I ν → Dec M c ν s L → c ν s = assemble ι ν L s
  lp4 : ∀ ν μ s t L L', s ∈ Base I ν → t ∈ Base I μ → ι.root ν = ι.root μ →
    Dec M c ν s L → Dec M c μ t L' → ViewEq s t L L'
  lp5 : ∀ ν Φ s L, Φ ∈ I ν → Completes I ν Φ s → Dec M c ν s L → c ν Φ = assemble ι ν L Φ

variable {I}

/-- A completion agrees with the actual table at each head. -/
theorem headAgree_of_completes {ν : ι.V} {Φ s : Table ι ν} (h : Completes I ν Φ s)
    (p : Plan ι) : HeadAgree ι Φ s p := by
  cases p with
  | ret => trivial
  | req x q _ =>
    intro d hd
    rw [h.2 x q (kindOf_of_datOf ι hd)]
    exact hd

/-- A normal base completes itself. -/
theorem completes_self {ν : ι.V} {s : Table ι ν} (hs : s ∈ Base I ν) : Completes I ν s s :=
  ⟨hs, fun _ _ _ => rfl⟩

/-- A normal base completes each of its marker rows. -/
theorem completes_mark {ν : ι.V} {s : Table ι ν} (hs : s ∈ Base I ν) (x : Ident)
    (k : Fin (M.r x)) : Completes I ν (mark M x k s) s := by
  refine ⟨hs, fun y q h => ?_⟩
  cases x <;> cases y
  · exact absurd ((M.body_kind _ _ _ _).symm.trans h) (M.kind_abn _)
  · rfl
  · rfl
  · exact absurd ((M.body_kind _ _ _ _).symm.trans h) (M.kind_abn _)

/-- A normal base completes the order row. -/
theorem completes_order {ν : ι.V} {s : Table ι ν} (hs : s ∈ Base I ν) :
    Completes I ν (orderRow M ν) s :=
  ⟨hs, fun _ _ h => absurd ((M.body_kind _ _ _ _).symm.trans h) (M.kind_abn _)⟩

/-- The runs of one plan meet the view equations at any two rows. -/
theorem viewEq_runOf {ν μ : ι.V} (s : Table ι ν) (t : Table ι μ) (p : Plan ι) :
    ViewEq s t (runOf ι p s) (runOf ι p t) := by
  cases p with
  | ret => exact ⟨rfl, fun _ _ _ _ h => nomatch h⟩
  | req y q' g =>
    refine ⟨rfl, fun x q k k' h h' hd => ?_⟩
    simp only [runOf, Sched.one.injEq] at h h'
    obtain ⟨rfl, hq, hk⟩ := h
    obtain ⟨-, hq', hk'⟩ := h'
    cases hq
    cases hq'
    rw [← eq_of_heq hk, ← eq_of_heq hk', hd]

/-- Report Lemmas 1 and 2 for a family: if `c` equals the answers of a plan on the legal rows
that a normal base `s` completes, and the marker rows and the order row of `s` are legal, then
`c` decodes at `s` to the run of the plan. -/
theorem dec_of_local {c : Family ι} {ν : ι.V} {s : Table ι ν} {p : Plan ι}
    (hs : s ∈ Base I ν) (hm : ∀ x k, mark M x k s ∈ I ν) (ho : orderRow M ν ∈ I ν)
    (hp : ∀ Φ, Φ ∈ I ν → Completes I ν Φ s → c ν Φ = exec ι ν Φ p) :
    Dec M c ν s (runOf ι p s) := by
  refine (dec_congr M (fun x k => ?_) ?_ _).mpr
    (dec_exec M (c := fun ν' Φ => exec ι ν' Φ p) s hs.2 p fun _ => rfl)
  · rw [hp _ (hm x k) (completes_mark M hs x k)]
  · rw [hp _ ho (completes_order M hs)]

/-- Local sources (report Lemmas 1 to 3): if each normal base `s` has a plan whose answers equal
`c` on the legal rows that `s` completes, then LP1, LP2, LP3 and LP5 hold. LP4 is the gluing
condition. -/
theorem local_sound {c : Family ι} (hcode : HCode M I) (hord : HOrd M I)
    (hloc : ∀ ν s, s ∈ Base I ν → ∃ p : Plan ι,
      ∀ Φ, Φ ∈ I ν → Completes I ν Φ s → c ν Φ = exec ι ν Φ p) :
    (∀ ν s, s ∈ Base I ν → kindOf (c ν s) = .normal) ∧
      (∀ ν s, s ∈ Base I ν → ∃ L, Dec M c ν s L) ∧
      (∀ ν s L, s ∈ Base I ν → Dec M c ν s L → c ν s = assemble ι ν L s) ∧
      (∀ ν Φ s L, Φ ∈ I ν → Completes I ν Φ s → Dec M c ν s L → c ν Φ = assemble ι ν L Φ) := by
  have hdec : ∀ ν s, s ∈ Base I ν → ∃ p : Plan ι,
      (∀ Φ, Φ ∈ I ν → Completes I ν Φ s → c ν Φ = exec ι ν Φ p) ∧
        Dec M c ν s (runOf ι p s) := by
    intro ν s hs
    obtain ⟨p, hp⟩ := hloc ν s hs
    exact ⟨p, hp, dec_of_local M hs (fun x k => hcode ν s x k hs) (hord ν s hs) hp⟩
  have h5 : ∀ ν Φ s L, Φ ∈ I ν → Completes I ν Φ s → Dec M c ν s L →
      c ν Φ = assemble ι ν L Φ := by
    intro ν Φ s L hΦ hc hL
    obtain ⟨p, hp, hd⟩ := hdec ν s hc.1
    rw [dec_unique M hL hd, hp Φ hΦ hc]
    exact exec_eq_assemble ι Φ s p (headAgree_of_completes hc p)
  refine ⟨fun ν s hs => ?_, fun ν s hs => ?_, fun ν s L hs hL => h5 ν s s L hs.1
    (completes_self hs) hL, h5⟩
  · obtain ⟨p, hp, -⟩ := hdec ν s hs
    rw [hp s hs.1 (completes_self hs)]
    exact kindOf_exec_of_normal ι ν s hs.2 p
  · obtain ⟨p, -, hd⟩ := hdec ν s hs
    exact ⟨_, hd⟩

/-- The decoded schedule of a source family at a normal base with legal marker and order rows
is its run there. -/
theorem dec_of_source (t : Source ι) {c : Family ι}
    (hc : ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ) {ν : ι.V} {s : Table ι ν}
    (hs : s ∈ Base I ν) (hm : ∀ x k, mark M x k s ∈ I ν) (ho : orderRow M ν ∈ I ν) :
    Dec M c ν s (runOf ι (t (ι.root ν)) s) :=
  dec_of_local M hs hm ho fun Φ hΦ _ => hc ν Φ hΦ

/-- Soundness (report lines 332-340; lines 249-253): the family of a source meets LP1 to
LP5 on every legal domain whose marker rows and order rows are legal. Normal completion is not
used. -/
theorem legalProbe_of_source (hcode : HCode M I) (hord : HOrd M I) (t : Source ι)
    {c : Family ι} (hc : ∀ ν Φ, Φ ∈ I ν → c ν Φ = interpret ι t ν Φ) : LegalProbe M I c := by
  obtain ⟨h1, h2, h3, h5⟩ := local_sound M hcode hord fun ν _ _ =>
    ⟨t (ι.root ν), fun Φ hΦ _ => hc ν Φ hΦ⟩
  refine ⟨h1, h2, h3, fun ν μ s s' L L' hs hs' hr hL hL' => ?_, h5⟩
  rw [dec_unique M hL (dec_of_source M t hc hs (fun x k => hcode ν s x k hs) (hord ν s hs)),
    dec_unique M hL' (dec_of_source M t hc hs' (fun x k => hcode μ s' x k hs') (hord μ s' hs')),
    hr]
  exact viewEq_runOf s s' _

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_of_datOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_of_datOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_recast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_recast

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_after

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_eq_enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_eq_enter

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.closeG_eq_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.closeG_eq_close

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_abn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.enterG_abn

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_enterG_abn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_enterG_abn

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_closeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_closeG

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_ret

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_abn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_abn

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_of_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.kindOf_exec_of_normal

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.exec_req_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.exec_req_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.exec_eq_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.exec_eq_assemble

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.headAgree_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.headAgree_refl

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.assemble_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.assemble_first

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.assemble_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.assemble_second

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_self

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_other

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.mark_keep

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.usedAt_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.usedAt_unique

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_unique

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.usedAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.usedAt_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_congr

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_exec

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.headAgree_of_completes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.headAgree_of_completes

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_self

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_mark

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.completes_order

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.viewEq_runOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.viewEq_runOf

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_of_local

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.local_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.local_sound

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.dec_of_source

/-- info: 'Minerva.Affect.TrajectoryTwoPortLegalProbe.legalProbe_of_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortLegalProbe.legalProbe_of_source

end Minerva.Affect.TrajectoryTwoPortLegalProbe

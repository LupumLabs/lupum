import Minerva.Affect.Trajectory
import Minerva.Transition.RankedProjection

set_option autoImplicit false

/-!
# Operational eta for one-shot suspensions: a flat reference machine

This module is slice E2. It gives a deterministic reference machine with a heap of
ordinary suspension entries, a private heap of `Forward` cells, two ports, recoverable
pre-entry refusal, absorbing refusal and fault, three fault policies and an explicit loop. It
defines the erasure `qerase` and proves Theorem T1 for the machine (`eta_obs`) through
`Minerva.Transition.RankedProjection`.

Machine. A configuration has an ordinary heap, a private cell heap, a register file, a control
and a stack. Code reads registers by index from the top. A register that holds an owner moves
on use (it becomes `gone`); reusable data stays. `make` allocates an ordinary entry: a fresh
public label, a generation, two inert bodies and one captured environment. `fwd x` is the
marked forwarding construction: it moves the owner in `x` into a fresh private cell, and the
step is semantic and silent, matched by the source `ret x`. The reference cell has no commit
bit; the move rule removes its owner. The other `Mode` values are the E4 controls. A request
at an ordinary entry checks the entry state and the port guard. A rejection is a normal value
`inr (pair reason survivor)`: the survivor is the unentered owner. An acceptance consumes the
entry before the body runs. A request at a cell is administrative: it pushes a forwarding frame
`fw` and requests the target. A result that reaches `fw` passes through it administratively.
`refuse` and `fault` are absorbing; `fault` strands labels by the policy (`Policy.strand`,
admitted by the `Trajectory` policies, `strand_admits`). `loop` is a semantic silent self-step.

Erasure. `qerase` drops the private heap and the `fw` frames, replaces each owner by its root,
and replaces `fwd x` by `ret x` in every code position (`Code.erase`). Each cell stores its root
and its depth at allocation. Dispatch does not read them; erasure and the rank do. The
ordinary heap is not renamed: cells live in a separate namespace, so R1 holds with the identity
renaming.

Theorem. On the well-formed configurations (`WF`) of a reference variant, `qerase` with the
rank `2 * depth + fw frames` meets `RankedProjection.Ranked` (`ranked`). Hence
(`eta_obs`): for every program `K`, every initial heap `F` (the frame) whose captured
environments hold no cell owner (`hF : ∀ e ∈ F, ∀ v ∈ e.env, v.Ok 0`) and every fault policy,
finite runs, terminal runs and eventually quiet infinite runs of `K` correspond to those of
`Code.erase K` with the same visible word and the erased endpoint. A context with marked holes
`K[fwd x]` thus agrees with `K[ret x]`. The registers may also alias: the theorem holds for
`share := true` too, because the reference cell has no private state that a copy can observe.

Lemma map. C2 and C7 `take_erase`; C3 frame return in `sem_erase`; C4 and C5 `case` and
`split`, C6 `emit`, `close`, `gen`, `rekey` and `fault`, C9 `make` and C10 `fwd` (with
`root_new`), all in `eval_erase`; C11 the ordinary request in `sem_erase`; C12 and A1
`admin_erase`; C13 `sem_erase` with `wf_step`; S1 to S4 from `ranked` through
`RankedProjection`. M0: a configuration halts exactly at a value or an absorbing outcome with an
empty stack (`halt_iff`). The flat grammar of the intake (no `make` captures an owner) is a
special case: the proof does not use that restriction.

Non-claims. No typing: linearity is a dynamic move rule, and an ill-formed use goes to the
absorbing `wrong`. No nested capture theory (E3): ordinary capture of owners is in the machine
and in the theorem, but there is no birth-rank forest and no N2 to N6 lemma. The
`nested_*_agrees` pins in `OnceEtaExamples.lean` replace that theory. No generated
code: the extracted `desc::Once` advances the lease in `suspend` and holds no suspension in its
environment (P22); this is a reference machine under `Minerva.Affect`, not a Verification
leaf. Observations are the visible word and the erased endpoint, not the `T` answer object.
-/

namespace Minerva.Affect.OnceEta

open MinervaOrder.Spine
open Minerva.Transition.RankedProjection

/-! ## Syntax and configurations -/

/-- The two request ports of a suspension. -/
inductive Port where
  | force
  | discard
  deriving DecidableEq, Repr

/-- An owner: an ordinary entry name, or a private forwarding cell name. -/
inductive Owner where
  | ord (k : Nat)
  | fwd (n : Nat)
  deriving DecidableEq, Repr

/-- Runtime values. `gone` is a moved register. -/
inductive Val where
  | unit
  | nat (n : Nat)
  | own (o : Owner)
  | inl (v : Val)
  | inr (v : Val)
  | pair (a b : Val)
  | gone
  deriving DecidableEq, Repr

/-- Code. Registers are read by index from the top. `seq e k` binds the result of `e` as
register 0 of `k`. `case` and `split` push the payloads. `make f d cap fOk dOk` captures the
registers `cap` and has static port guards. `fwd x` is the marked forwarding construction. -/
inductive Code where
  | ret (x : Nat)
  | lit (n : Nat)
  | seq (e k : Code)
  | case (x : Nat) (l r : Code)
  | split (x : Nat) (k : Code)
  | inl (x : Nat)
  | emit (n : Nat)
  | make (f d : Code) (cap : List Nat) (fOk dOk : Bool)
  | fwd (x : Nat)
  | req (p : Port) (x : Nat)
  | close (x : Nat)
  | gen (x : Nat)
  | rekey (x : Nat)
  | refuse
  | fault (fp : List Nat)
  | loop
  deriving DecidableEq, Repr

/-- An ordinary entry. Its name is its heap index and its public label. `live` is the entry
permission; `isOpen` is the label. -/
structure Entry where
  gen : Nat
  live : Bool
  isOpen : Bool
  fOk : Bool
  dOk : Bool
  force : Code
  discard : Code
  env : List Val
  deriving DecidableEq, Repr

/-- The body that a port selects. -/
def Entry.body (e : Entry) : Port → Code
  | .force => e.force
  | .discard => e.discard

/-- The static guard of a port. -/
def Entry.guard (e : Entry) : Port → Bool
  | .force => e.fOk
  | .discard => e.dOk

/-- A private forwarding cell. `target` is the moved owner. `root` and `depth` are written at
allocation and never change; dispatch does not read them. `live` and `cached` are read only by
the variants of `Mode`. -/
structure Cell where
  target : Owner
  root : Owner
  depth : Nat
  live : Bool
  cached : Nat
  deriving DecidableEq, Repr

/-- Stack frames: a bind continuation with the register depth, a call return with the saved
registers, and a forwarding frame. -/
inductive Frame where
  | seq (k : Code) (depth : Nat)
  | call (saved : List Val)
  | fw (o : Owner)
  deriving DecidableEq, Repr

/-- Absorbing outcomes. `faulted X` carries the stranded labels. -/
inductive Abs where
  | refused
  | faulted (X : List Nat)
  | wrong
  deriving DecidableEq, Repr

/-- The control. -/
inductive Ctl where
  | eval (c : Code)
  | val (v : Val)
  | req (p : Port) (o : Owner)
  | done (a : Abs)
  deriving DecidableEq, Repr

/-- A configuration. -/
structure Cfg where
  heap : List Entry
  priv : List Cell
  regs : List Val
  ctl : Ctl
  stack : List Frame
  deriving DecidableEq, Repr

/-- Semantic labels: a silent semantic step or a public event. -/
inductive Lab where
  | tau
  | emit (n : Nat)
  deriving DecidableEq, Repr

/-- Public events are loud. -/
def Lab.loud : Lab → Bool
  | .tau => false
  | .emit _ => true

/-! ## Fault policies and variants -/

/-- The three fault policies. -/
inductive Policy where
  | returns
  | strands
  | strandsAll
  deriving DecidableEq, Repr

/-- The stranded labels at open labels `K` with fault footprint `fp`. -/
def Policy.strand : Policy → List Nat → List Nat → List Nat
  | .returns, _, _ => []
  | .strands, K, fp => K.filter (fun k => k ∈ fp)
  | .strandsAll, K, _ => K

/-- The `Trajectory` policy of each machine policy. -/
def Policy.toFault : Policy → Trajectory.FaultPolicy Nat
  | .returns => Trajectory.returns
  | .strands => Trajectory.strands
  | .strandsAll => Trajectory.strandsAll

/-- The machine choice is admitted by the `Trajectory` policy. -/
theorem strand_admits (P : Policy) (K fp : List Nat) :
    P.toFault.admits K.toFinset (P.strand K fp).toFinset := by
  cases P with
  | returns => rfl
  | strands =>
      intro k hk
      simp only [Policy.strand, List.mem_toFinset, List.mem_filter] at hk
      exact List.mem_toFinset.2 hk.1
  | strandsAll => show _ = _; rfl

/-- Forwarding variants. `reference` is the theorem's cell. The others are the E4 controls:
`early` commits the cell at dispatch and refuses a used cell; `late` commits only when the root
accepts; `rollback` revives the root at an unstranded fault; `cached` copies the generation at
construction and checks the copy; `bump` advances the root generation at construction. -/
inductive Mode where
  | reference
  | early
  | late
  | rollback
  | cached
  | bump
  deriving DecidableEq, Repr

/-- A machine variant: a fault policy, register aliasing and a forwarding mode. -/
structure Variant where
  policy : Policy
  share : Bool
  mode : Mode
  deriving DecidableEq, Repr

/-! ## Registers, roots and the heap -/

/-- A value that holds an owner. -/
def Val.owned : Val → Bool
  | .own _ => true
  | .inl v => v.owned
  | .inr v => v.owned
  | .pair a b => a.owned || b.owned
  | _ => false

/-- Read register `x`. An owned value moves out unless registers share. -/
def take (share : Bool) (x : Nat) (regs : List Val) : Option (Val × List Val) :=
  match regs[x]? with
  | none => none
  | some v => some (v, if !share && v.owned then regs.set x .gone else regs)

/-- Read several registers in order. -/
def takeMany (share : Bool) : List Nat → List Val → Option (List Val × List Val)
  | [], regs => some ([], regs)
  | x :: xs, regs =>
      match take share x regs with
      | none => none
      | some (v, regs') =>
          match takeMany share xs regs' with
          | none => none
          | some (vs, regs'') => some (v :: vs, regs'')

/-- The root of an owner: the stored root of a cell; an ordinary or dangling owner is its own
root. -/
def root (priv : List Cell) : Owner → Owner
  | .ord k => .ord k
  | .fwd n =>
      match priv[n]? with
      | some c => c.root
      | none => .fwd n

/-- The forwarding depth of an owner. -/
def depth (priv : List Cell) : Owner → Nat
  | .ord _ => 0
  | .fwd n =>
      match priv[n]? with
      | some c => c.depth
      | none => 0

/-- The public generation at an owner, read through its root. -/
def genAt (heap : List Entry) (priv : List Cell) (o : Owner) : Nat :=
  match root priv o with
  | .ord k =>
      match heap[k]? with
      | some e => e.gen
      | none => 0
  | .fwd _ => 0

/-- The cell that `fwd` allocates for owner `o`. -/
def newCell (heap : List Entry) (priv : List Cell) (o : Owner) : Cell :=
  ⟨o, root priv o, depth priv o + 1, true, genAt heap priv o⟩

/-- Advance the generation of an ordinary root. -/
def bumpGen (heap : List Entry) : Owner → List Entry
  | .ord k =>
      match heap[k]? with
      | some e => heap.set k { e with gen := e.gen + 1 }
      | none => heap
  | .fwd _ => heap

/-- The open labels. -/
def openKeys (heap : List Entry) : List Nat :=
  (List.range heap.length).filter (fun k => (heap[k]?.map Entry.isOpen).getD false)

/-- The labels that the registers of a fault footprint hold. -/
def labelsOf (fp : List Nat) (regs : List Val) : List Nat :=
  fp.filterMap (fun x : Nat =>
    match (regs[x]? : Option Val) with
    | some (.nat k) => some k
    | _ => none)

/-- The pre-entry decision of an ordinary root. -/
def accepts (heap : List Entry) (p : Port) : Owner → Bool
  | .ord k =>
      match heap[k]? with
      | some e => e.live && e.guard p
      | none => false
  | .fwd _ => false

/-- A recoverable refusal: reason and survivor. -/
def reject (reason : Nat) (o : Owner) : Ctl := .val (.inr (.pair (.nat reason) (.own o)))

/-! ## The step function -/

/-- A step result: `none` halts; `some (none, d)` is administrative; `some (some a, d)` is
semantic with label `a`. -/
abbrev Result := Option (Option Lab × Cfg)

/-- A silent semantic step. -/
def tau (d : Cfg) : Result := some (some .tau, d)

/-- An administrative step. -/
def admin (d : Cfg) : Result := some (none, d)

/-- The absorbing ill-formed outcome. -/
def toWrong (d : Cfg) : Result := tau { d with ctl := .done .wrong }

/-- The heap after a `fwd` construction: changed only by `bump`. -/
def fwdHeap (V : Variant) (d : Cfg) (o : Owner) : List Entry :=
  if V.mode = .bump then bumpGen d.heap (root d.priv o) else d.heap

/-- Evaluation of code. -/
def evalStep (V : Variant) (d : Cfg) : Code → Result
  | .ret x =>
      match take V.share x d.regs with
      | some (v, rs) => tau { d with regs := rs, ctl := .val v }
      | none => toWrong d
  | .lit n => tau { d with ctl := .val (.nat n) }
  | .seq e k => tau { d with ctl := .eval e, stack := .seq k d.regs.length :: d.stack }
  | .case x l r =>
      match take V.share x d.regs with
      | some (.inl v, rs) => tau { d with regs := v :: rs, ctl := .eval l }
      | some (.inr v, rs) => tau { d with regs := v :: rs, ctl := .eval r }
      | _ => toWrong d
  | .split x k =>
      match take V.share x d.regs with
      | some (.pair a b, rs) => tau { d with regs := b :: a :: rs, ctl := .eval k }
      | _ => toWrong d
  | .inl x =>
      match take V.share x d.regs with
      | some (v, rs) => tau { d with regs := rs, ctl := .val (.inl v) }
      | none => toWrong d
  | .emit n => some (some (.emit n), { d with ctl := .val .unit })
  | .make f g cap fOk dOk =>
      match takeMany V.share cap d.regs with
      | some (env, rs) =>
          tau { d with heap := d.heap ++ [⟨0, true, true, fOk, dOk, f, g, env⟩], regs := rs,
                       ctl := .val (.own (.ord d.heap.length)) }
      | none => toWrong d
  | .fwd x =>
      match take V.share x d.regs with
      | some (.own o, rs) =>
          tau { d with heap := fwdHeap V d o, priv := d.priv ++ [newCell d.heap d.priv o],
                       regs := rs, ctl := .val (.own (.fwd d.priv.length)) }
      | some (v, rs) => tau { d with regs := rs, ctl := .val v }
      | none => toWrong d
  | .req p x =>
      match take V.share x d.regs with
      | some (.own o, rs) => tau { d with regs := rs, ctl := .req p o }
      | _ => toWrong d
  | .close x =>
      match d.regs[x]? with
      | some (.nat k) =>
          match d.heap[k]? with
          | some e => tau { d with heap := d.heap.set k { e with isOpen := false },
                                   ctl := .val .unit }
          | none => toWrong d
      | _ => toWrong d
  | .gen x =>
      match d.regs[x]? with
      | some (.own o) =>
          match root d.priv o with
          | .ord k =>
              match d.heap[k]? with
              | some e => tau { d with ctl := .val (.nat e.gen) }
              | none => toWrong d
          | .fwd _ => toWrong d
      | _ => toWrong d
  | .rekey x =>
      match d.regs[x]? with
      | some (.own o) =>
          match root d.priv o with
          | .ord k =>
              match d.heap[k]? with
              | some e => tau { d with heap := d.heap.set k { e with gen := e.gen + 1 },
                                       ctl := .val .unit }
              | none => toWrong d
          | .fwd _ => toWrong d
      | _ => toWrong d
  | .refuse => tau { d with ctl := .done .refused }
  | .fault fp =>
      tau { d with ctl := .done (.faulted (V.policy.strand (openKeys d.heap) (labelsOf fp d.regs))) }
  | .loop => tau d

/-- A value meets the top frame. -/
def retStep (d : Cfg) (v : Val) : Result :=
  match d.stack with
  | [] => none
  | .seq k n :: s =>
      tau { d with regs := v :: d.regs.drop (d.regs.length - n), ctl := .eval k, stack := s }
  | .call saved :: s => tau { d with regs := saved, stack := s }
  | .fw _ :: s => admin { d with stack := s }

/-- The heap after an absorbing outcome passes a forwarding frame: changed only by
`rollback`, which revives an unstranded root after a fault. -/
def unwindHeap (V : Variant) (d : Cfg) (a : Abs) (o : Owner) : List Entry :=
  if V.mode = .rollback then
    match a, root d.priv o with
    | .faulted X, .ord k =>
        if k ∈ X then d.heap
        else
          match d.heap[k]? with
          | some e => d.heap.set k { e with live := true }
          | none => d.heap
    | _, _ => d.heap
  else d.heap

/-- An absorbing outcome unwinds one frame. -/
def abortStep (V : Variant) (d : Cfg) (a : Abs) : Result :=
  match d.stack with
  | [] => none
  | .seq _ _ :: s => tau { d with stack := s }
  | .call _ :: s => tau { d with stack := s }
  | .fw o :: s => admin { d with heap := unwindHeap V d a o, stack := s }

/-- A request at a cell. -/
def cellStep (V : Variant) (d : Cfg) (p : Port) (n : Nat) (c : Cell) : Result :=
  let forward (priv : List Cell) : Result :=
    admin { d with priv := priv, ctl := .req p c.target, stack := .fw (.fwd n) :: d.stack }
  match V.mode with
  | .early =>
      if c.live then forward (d.priv.set n { c with live := false })
      else tau { d with ctl := reject 1 (.fwd n) }
  | .late =>
      if c.live then
        forward (if accepts d.heap p (root d.priv (.fwd n)) then
          d.priv.set n { c with live := false } else d.priv)
      else tau { d with ctl := reject 1 (.fwd n) }
  | .cached =>
      if c.cached = genAt d.heap d.priv (.fwd n) then forward d.priv
      else tau { d with ctl := reject 2 (.fwd n) }
  | _ => forward d.priv

/-- A request. -/
def reqStep (V : Variant) (d : Cfg) (p : Port) : Owner → Result
  | .ord k =>
      match d.heap[k]? with
      | none => toWrong d
      | some e =>
          if e.live then
            if e.guard p then
              tau { d with heap := d.heap.set k { e with live := false },
                           regs := .nat k :: e.env, ctl := .eval (e.body p),
                           stack := .call d.regs :: d.stack }
            else tau { d with ctl := reject 0 (.ord k) }
          else tau { d with ctl := reject 1 (.ord k) }
  | .fwd n =>
      match d.priv[n]? with
      | none => toWrong d
      | some c => cellStep V d p n c

/-- The deterministic step function. -/
def step (V : Variant) (d : Cfg) : Result :=
  match d.ctl with
  | .eval c => evalStep V d c
  | .val v => retStep d v
  | .done a => abortStep V d a
  | .req p o => reqStep V d p o


/-! ## Erasure -/

/-- Values: each owner becomes its root. -/
def Val.erase (priv : List Cell) : Val → Val
  | .unit => .unit
  | .nat n => .nat n
  | .own o => .own (root priv o)
  | .inl v => .inl (v.erase priv)
  | .inr v => .inr (v.erase priv)
  | .pair a b => .pair (a.erase priv) (b.erase priv)
  | .gone => .gone

/-- Code: the marked construction `fwd x` becomes `ret x` (`Ec` of the report). -/
def Code.erase : Code → Code
  | .ret x => .ret x
  | .lit n => .lit n
  | .seq e k => .seq e.erase k.erase
  | .case x l r => .case x l.erase r.erase
  | .split x k => .split x k.erase
  | .inl x => .inl x
  | .emit n => .emit n
  | .make f g cap fOk dOk => .make f.erase g.erase cap fOk dOk
  | .fwd x => .ret x
  | .req p x => .req p x
  | .close x => .close x
  | .gen x => .gen x
  | .rekey x => .rekey x
  | .refuse => .refuse
  | .fault fp => .fault fp
  | .loop => .loop

/-- Entries: erased bodies and an erased environment. -/
def Entry.erase (priv : List Cell) (e : Entry) : Entry :=
  { e with force := e.force.erase, discard := e.discard.erase, env := e.env.map (Val.erase priv) }

/-- Stacks: forwarding frames disappear. -/
def eraseStack (priv : List Cell) : List Frame → List Frame
  | [] => []
  | .seq k n :: s => .seq k.erase n :: eraseStack priv s
  | .call saved :: s => .call (saved.map (Val.erase priv)) :: eraseStack priv s
  | .fw _ :: s => eraseStack priv s

/-- Controls: a request goes to the root. -/
def Ctl.erase (priv : List Cell) : Ctl → Ctl
  | .eval c => .eval c.erase
  | .val v => .val (v.erase priv)
  | .req p o => .req p (root priv o)
  | .done a => .done a

/-- `qerase`: drop the private heap and the forwarding frames, root every owner, erase every
marked construction. -/
def qerase (d : Cfg) : Cfg :=
  ⟨d.heap.map (Entry.erase d.priv), [], d.regs.map (Val.erase d.priv), d.ctl.erase d.priv,
    eraseStack d.priv d.stack⟩

theorem owned_erase (priv : List Cell) (v : Val) : (v.erase priv).owned = v.owned := by
  induction v with
  | pair a b iha ihb => simp [Val.erase, Val.owned, iha, ihb]
  | inl v ih => simp [Val.erase, Val.owned, ih]
  | inr v ih => simp [Val.erase, Val.owned, ih]
  | _ => rfl

theorem root_nil (o : Owner) : root [] o = o := by
  cases o <;> rfl

theorem erase_nil (v : Val) : v.erase [] = v := by
  induction v with
  | own o => simp [Val.erase, root_nil]
  | pair a b iha ihb => simp [Val.erase, iha, ihb]
  | inl v ih => simp [Val.erase, ih]
  | inr v ih => simp [Val.erase, ih]
  | _ => rfl

/-- C2 and C7: reading a register commutes with erasure. -/
theorem take_erase (share : Bool) (x : Nat) (priv : List Cell) (regs : List Val) :
    take share x (regs.map (Val.erase priv)) =
      (take share x regs).map (fun q => (q.1.erase priv, q.2.map (Val.erase priv))) := by
  unfold take
  rw [List.getElem?_map]
  cases regs[x]? with
  | none => rfl
  | some v =>
      simp only [Option.map_some, owned_erase]
      split <;> simp [List.map_set, Val.erase]

theorem takeMany_erase (share : Bool) (xs : List Nat) (priv : List Cell) (regs : List Val) :
    takeMany share xs (regs.map (Val.erase priv)) =
      (takeMany share xs regs).map
        (fun q => (q.1.map (Val.erase priv), q.2.map (Val.erase priv))) := by
  induction xs generalizing regs with
  | nil => rfl
  | cons x xs ih =>
      simp only [takeMany, take_erase]
      cases take share x regs with
      | none => rfl
      | some q =>
          simp only [Option.map_some, ih]
          cases takeMany share xs q.2 with
          | none => rfl
          | some r => rfl

theorem openKeys_erase (priv : List Cell) (heap : List Entry) :
    openKeys (heap.map (Entry.erase priv)) = openKeys heap := by
  simp only [openKeys, List.length_map, List.getElem?_map, Option.map_map]
  rfl

theorem labelsOf_erase (priv : List Cell) (fp : List Nat) (regs : List Val) :
    labelsOf fp (regs.map (Val.erase priv)) = labelsOf fp regs := by
  unfold labelsOf
  congr 1
  funext x
  rw [List.getElem?_map]
  cases regs[x]? with
  | none => rfl
  | some v => cases v <;> rfl

theorem body_erase (priv : List Cell) (e : Entry) (p : Port) :
    (e.erase priv).body p = (e.body p).erase := by
  cases p <;> rfl

theorem live_erase (priv : List Cell) (e : Entry) : (e.erase priv).live = e.live := rfl

theorem env_erase (priv : List Cell) (e : Entry) :
    (e.erase priv).env = e.env.map (Val.erase priv) := rfl

theorem consume_erase (priv : List Cell) (e : Entry) :
    ({ e with live := false } : Entry).erase priv = { e.erase priv with live := false } := rfl

theorem guard_erase (priv : List Cell) (e : Entry) (p : Port) :
    (e.erase priv).guard p = e.guard p := by
  cases p <;> rfl


/-! ## Well-formed configurations -/

/-- An owner names an allocated cell or an ordinary entry. -/
def Owner.Ok (b : Nat) : Owner → Prop
  | .ord _ => True
  | .fwd n => n < b

/-- Every owner of a value names an allocated cell or an ordinary entry. -/
def Val.Ok (b : Nat) : Val → Prop
  | .own o => o.Ok b
  | .inl v => v.Ok b
  | .inr v => v.Ok b
  | .pair a c => a.Ok b ∧ c.Ok b
  | _ => True

/-- Frames hold well-formed owners. -/
def Frame.Ok (b : Nat) : Frame → Prop
  | .seq _ _ => True
  | .call saved => ∀ v ∈ saved, v.Ok b
  | .fw o => o.Ok b

/-- Controls hold well-formed owners. -/
def Ctl.Ok (b : Nat) : Ctl → Prop
  | .val v => v.Ok b
  | .req _ o => o.Ok b
  | _ => True

/-- A cell agrees with its target: the stored root and depth follow one step. -/
def Cell.Ok (priv : List Cell) (c : Cell) : Prop :=
  match c.target with
  | .ord k => c.root = .ord k ∧ c.depth = 1
  | .fwd m => ∃ c', priv[m]? = some c' ∧ c.root = c'.root ∧ c.depth = c'.depth + 1

/-- Well-formed configurations: owners name allocated cells, and cells agree with their
targets (M1 for the private heap). -/
structure WF (d : Cfg) : Prop where
  regs : ∀ v ∈ d.regs, v.Ok d.priv.length
  heap : ∀ e ∈ d.heap, ∀ v ∈ e.env, v.Ok d.priv.length
  stack : ∀ f ∈ d.stack, f.Ok d.priv.length
  ctl : d.ctl.Ok d.priv.length
  cells : ∀ c ∈ d.priv, c.Ok d.priv

theorem Owner.Ok.mono {b b' : Nat} (h : b ≤ b') {o : Owner} (ho : o.Ok b) : o.Ok b' := by
  cases o with
  | ord => trivial
  | fwd n => exact Nat.lt_of_lt_of_le ho h

theorem Val.Ok.mono {b b' : Nat} (h : b ≤ b') {v : Val} (hv : v.Ok b) : v.Ok b' := by
  induction v with
  | own o => exact Owner.Ok.mono h hv
  | inl v ih => exact ih hv
  | inr v ih => exact ih hv
  | pair a c iha ihc => exact ⟨iha hv.1, ihc hv.2⟩
  | _ => trivial

theorem Frame.Ok.mono {b b' : Nat} (h : b ≤ b') {f : Frame} (hf : f.Ok b) : f.Ok b' := by
  cases f with
  | seq => trivial
  | call saved => exact fun v hv => Val.Ok.mono h (hf v hv)
  | fw o => exact Owner.Ok.mono h hf

theorem root_snoc {priv : List Cell} (c : Cell) {o : Owner} (h : o.Ok priv.length) :
    root (priv ++ [c]) o = root priv o := by
  cases o with
  | ord => rfl
  | fwd n => simp [root, List.getElem?_append_left (show n < priv.length from h)]

theorem depth_snoc {priv : List Cell} (c : Cell) {o : Owner} (h : o.Ok priv.length) :
    depth (priv ++ [c]) o = depth priv o := by
  cases o with
  | ord => rfl
  | fwd n => simp [depth, List.getElem?_append_left (show n < priv.length from h)]

theorem erase_snoc {priv : List Cell} (c : Cell) {v : Val} (h : v.Ok priv.length) :
    v.erase (priv ++ [c]) = v.erase priv := by
  induction v with
  | own o => simp [Val.erase, root_snoc c h]
  | inl v ih => simp [Val.erase, ih h]
  | inr v ih => simp [Val.erase, ih h]
  | pair a b iha ihb => simp [Val.erase, iha h.1, ihb h.2]
  | _ => rfl

theorem map_erase_snoc {priv : List Cell} (c : Cell) {l : List Val}
    (h : ∀ v ∈ l, v.Ok priv.length) : l.map (Val.erase (priv ++ [c])) = l.map (Val.erase priv) :=
  List.map_congr_left (fun v hv => erase_snoc c (h v hv))

theorem heap_erase_snoc {priv : List Cell} (c : Cell) {heap : List Entry}
    (h : ∀ e ∈ heap, ∀ v ∈ e.env, v.Ok priv.length) :
    heap.map (Entry.erase (priv ++ [c])) = heap.map (Entry.erase priv) :=
  List.map_congr_left (fun e he => by simp [Entry.erase, map_erase_snoc c (h e he)])

theorem stack_erase_snoc {priv : List Cell} (c : Cell) {s : List Frame}
    (h : ∀ f ∈ s, f.Ok priv.length) : eraseStack (priv ++ [c]) s = eraseStack priv s := by
  induction s with
  | nil => rfl
  | cons f s ih =>
      have hs := fun g hg => h g (List.mem_cons_of_mem f hg)
      cases f with
      | seq k n => simp [eraseStack, ih hs]
      | call saved =>
          have hf : ∀ v ∈ saved, v.Ok priv.length := h _ List.mem_cons_self
          simp [eraseStack, ih hs, map_erase_snoc c hf]
      | fw o => simp [eraseStack, ih hs]

theorem Cell.Ok.snoc {priv : List Cell} (c₀ : Cell) {c : Cell} (h : c.Ok priv) :
    c.Ok (priv ++ [c₀]) := by
  unfold Cell.Ok at h ⊢
  revert h
  cases c.target with
  | ord k => exact id
  | fwd m =>
      rintro ⟨c', hc', hr, hd⟩
      have hm : m < priv.length := (List.getElem?_eq_some_iff.1 hc').1
      exact ⟨c', by rw [List.getElem?_append_left hm]; exact hc', hr, hd⟩

/-- The new cell agrees with its target. -/
theorem newCell_ok (heap : List Entry) {priv : List Cell} {o : Owner} (h : o.Ok priv.length) :
    (newCell heap priv o).Ok (priv ++ [newCell heap priv o]) := by
  cases o with
  | ord k => exact ⟨rfl, rfl⟩
  | fwd m =>
      have hm : m < priv.length := h
      refine ⟨priv[m], ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left hm]; exact List.getElem?_eq_getElem hm
      · simp [newCell, root, List.getElem?_eq_getElem hm]
      · simp [newCell, depth, List.getElem?_eq_getElem hm]

theorem root_new (heap : List Entry) (priv : List Cell) (o : Owner) :
    root (priv ++ [newCell heap priv o]) (.fwd priv.length) = root priv o := by
  simp [root, newCell]

theorem take_ok {share : Bool} {x : Nat} {b : Nat} {regs : List Val} {v : Val} {rs : List Val}
    (h : ∀ w ∈ regs, w.Ok b) (ht : take share x regs = some (v, rs)) :
    v.Ok b ∧ ∀ w ∈ rs, w.Ok b := by
  unfold take at ht
  cases hx : regs[x]? with
  | none => simp [hx] at ht
  | some w =>
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨h _ (List.mem_of_getElem? hx), ?_⟩
      split
      · intro u hu
        rcases List.mem_or_eq_of_mem_set hu with hu | hu
        · exact h u hu
        · subst hu; trivial
      · exact h

theorem takeMany_ok {share : Bool} {b : Nat} :
    ∀ {xs : List Nat} {regs : List Val} {vs : List Val} {rs : List Val},
      (∀ w ∈ regs, w.Ok b) → takeMany share xs regs = some (vs, rs) →
        (∀ w ∈ vs, w.Ok b) ∧ ∀ w ∈ rs, w.Ok b
  | [], regs, vs, rs, h, ht => by
      simp only [takeMany, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨fun _ hw => absurd hw List.not_mem_nil, h⟩
  | x :: xs, regs, vs, rs, h, ht => by
      simp only [takeMany] at ht
      cases h1 : take share x regs with
      | none => simp [h1] at ht
      | some q =>
          obtain ⟨v, regs'⟩ := q
          have ⟨hv, hregs'⟩ := take_ok h h1
          cases h2 : takeMany share xs regs' with
          | none => simp [h1, h2] at ht
          | some r =>
              obtain ⟨vs', rs'⟩ := r
              simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              have ⟨hvs, hrs⟩ := takeMany_ok hregs' h2
              refine ⟨fun w hw => ?_, hrs⟩
              rcases List.mem_cons.1 hw with hw | hw
              · exact hw ▸ hv
              · exact hvs w hw

theorem heap_set_ok {b : Nat} {heap : List Entry} {k : Nat} {e e' : Entry}
    (h : ∀ e ∈ heap, ∀ v ∈ e.env, v.Ok b) (hk : heap[k]? = some e) (henv : e'.env = e.env) :
    ∀ e ∈ heap.set k e', ∀ v ∈ e.env, v.Ok b := by
  intro u hu
  rcases List.mem_or_eq_of_mem_set hu with hu | hu
  · exact h u hu
  · subst hu; rw [henv]; exact h e (List.mem_of_getElem? hk)


/-! ## Commutation of the semantic steps -/

/-- Evaluation is never administrative. -/
theorem evalStep_not_admin (V : Variant) (d : Cfg) (c : Code) (d' : Cfg) :
    evalStep V d c ≠ some (none, d') := by
  cases c <;> simp only [evalStep] <;> (repeat' split) <;> simp [tau, toWrong]

theorem qerase_regs_get (d : Cfg) (x : Nat) :
    (qerase d).regs[x]? = (d.regs[x]?).map (Val.erase d.priv) := by
  simp [qerase, List.getElem?_map]

/-- C2 to C9 and C10: every evaluation step commutes with erasure. `fwd x` erases to `ret x`:
the allocation is the semantic step that matches the source return. -/
theorem eval_erase {V : Variant} (hV : V.mode = .reference) {d : Cfg} (wf : WF d) (c : Code) :
    evalStep V (qerase d) c.erase = (evalStep V d c).map (fun q => (q.1, qerase q.2)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases c with
  | ret x =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases take V.share x regs with
      | none => rfl
      | some q => rfl
  | lit n => rfl
  | seq e k => simp [Code.erase, evalStep, qerase, tau, eraseStack, Ctl.erase]
  | case x l r =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases take V.share x regs with
      | none => rfl
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v <;> rfl
  | split x k =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases take V.share x regs with
      | none => rfl
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v <;> rfl
  | inl x =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases take V.share x regs with
      | none => rfl
      | some q => rfl
  | emit n => rfl
  | make f g cap fOk dOk =>
      simp only [Code.erase, evalStep, qerase, takeMany_erase]
      cases takeMany V.share cap regs with
      | none => rfl
      | some q =>
          obtain ⟨env, rs⟩ := q
          simp [tau, Entry.erase, Ctl.erase, Val.erase, root]
  | fwd x =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases ht : take V.share x regs with
      | none => rfl
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          cases v with
          | own o =>
              have ho : o.Ok priv.length := hv
              simp only [Option.map_some, Val.erase, tau, fwdHeap, hV, reduceCtorEq, if_false,
                Option.some.injEq, Prod.mk.injEq, true_and]
              simp only [heap_erase_snoc _ wf.heap, map_erase_snoc _ hrs,
                stack_erase_snoc _ wf.stack, Ctl.erase, Val.erase, root_new]
          | _ => rfl
  | req p x =>
      simp only [Code.erase, evalStep, qerase, take_erase]
      cases take V.share x regs with
      | none => rfl
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v <;> rfl
  | close x =>
      simp only [Code.erase, evalStep]
      rw [qerase_regs_get]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | nat k =>
              simp only [Option.map_some, Val.erase, qerase, List.getElem?_map]
              cases heap[k]? with
              | none => rfl
              | some e => simp [tau, List.map_set, Entry.erase, Ctl.erase, Val.erase]
          | _ => rfl
  | gen x =>
      simp only [Code.erase, evalStep]
      rw [qerase_regs_get]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only [Option.map_some, Val.erase, qerase, root_nil]
              cases root priv o with
              | fwd => rfl
              | ord k =>
                  simp only [List.getElem?_map]
                  cases heap[k]? with
                  | none => rfl
                  | some e => rfl
          | _ => rfl
  | rekey x =>
      simp only [Code.erase, evalStep]
      rw [qerase_regs_get]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only [Option.map_some, Val.erase, qerase, root_nil]
              cases root priv o with
              | fwd => rfl
              | ord k =>
                  simp only [List.getElem?_map]
                  cases heap[k]? with
                  | none => rfl
                  | some e => simp [tau, List.map_set, Entry.erase, Ctl.erase, Val.erase]
          | _ => rfl
  | refuse => rfl
  | fault fp => simp [Code.erase, evalStep, qerase, tau, openKeys_erase, labelsOf_erase, Ctl.erase]
  | loop => rfl


/-- C3 and C11: frame return, unwinding and the ordinary request commute with erasure; with
C2 to C10 (`eval_erase`) every step that is not administrative commutes (C13, local form). -/
theorem sem_erase {V : Variant} (hV : V.mode = .reference) {d : Cfg} (wf : WF d)
    (hna : ∀ d', step V d ≠ some (none, d')) :
    step V (qerase d) = (step V d).map (fun q => (q.1, qerase q.2)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c => exact eval_erase hV wf c
  | val v =>
      cases stack with
      | nil => rfl
      | cons f s =>
          cases f with
          | seq k n =>
              simp [step, retStep, qerase, eraseStack, Ctl.erase, tau, List.map_drop]
          | call saved => rfl
          | fw o => exact (hna _ rfl).elim
  | done a =>
      cases stack with
      | nil => rfl
      | cons f s =>
          cases f with
          | seq k n => rfl
          | call saved => rfl
          | fw o => exact (hna _ rfl).elim
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, qerase, Ctl.erase, root, reqStep, List.getElem?_map]
          cases heap[k]? with
          | none => rfl
          | some e =>
              simp only [Option.map_some, guard_erase, live_erase]
              by_cases hl : e.live
              · by_cases hg : e.guard p
                · simp [hl, hg, tau, List.map_set, body_erase, eraseStack, Val.erase, consume_erase,
                    env_erase]
                · simp [hl, hg, tau, reject, Val.erase, root]
              · simp [hl, tau, reject, Val.erase, root]
      | fwd n =>
          cases hn : priv[n]? with
          | none => simp [step, qerase, Ctl.erase, root, hn, reqStep, toWrong, tau]
          | some c =>
              have : step V ⟨heap, priv, regs, .req p (.fwd n), stack⟩ =
                  some (none, ⟨heap, priv, regs, .req p c.target, .fw (.fwd n) :: stack⟩) := by
                simp [step, reqStep, hn, cellStep, hV, admin]
              exact (hna _ this).elim

/-! ## Administrative steps and the rank -/

/-- The number of forwarding frames. -/
def fwCount : List Frame → Nat
  | [] => 0
  | .fw _ :: s => fwCount s + 1
  | .seq _ _ :: s => fwCount s
  | .call _ :: s => fwCount s

/-- The forwarding depth of a pending request. -/
def ctlDepth (priv : List Cell) : Ctl → Nat
  | .req _ o => depth priv o
  | _ => 0

/-- The administrative rank (M6): twice the pending depth plus the forwarding frames. -/
def rank (d : Cfg) : Nat := 2 * ctlDepth d.priv d.ctl + fwCount d.stack

/-- A well-formed cell's stored root and depth follow its target. -/
theorem cell_follows {priv : List Cell} (cells : ∀ c ∈ priv, c.Ok priv) {n : Nat} {c : Cell}
    (hn : priv[n]? = some c) :
    root priv c.target = c.root ∧ depth priv c.target + 1 = c.depth := by
  have hc := cells c (List.mem_of_getElem? hn)
  unfold Cell.Ok at hc
  revert hc
  cases c.target with
  | ord k => rintro ⟨hr, hd⟩; exact ⟨hr.symm, by simp [depth, hd]⟩
  | fwd m =>
      rintro ⟨c', hc', hr, hd⟩
      exact ⟨by simp [root, hc', hr], by simp [depth, hc', hd]⟩

/-- C12 and A1: an administrative step keeps the erasure and lowers the rank. -/
theorem admin_erase {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} (wf : WF d)
    (h : step V d = some (none, d')) : qerase d' = qerase d ∧ rank d' < rank d := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c => exact absurd h (evalStep_not_admin V _ c d')
  | val v =>
      cases stack with
      | nil => simp [step, retStep] at h
      | cons f s =>
          cases f with
          | seq k n => simp [step, retStep, tau] at h
          | call saved => simp [step, retStep, tau] at h
          | fw o =>
              simp only [step, retStep, admin, Option.some.injEq, Prod.mk.injEq, true_and] at h
              subst h
              refine ⟨by simp [qerase, eraseStack], ?_⟩
              simp [rank, fwCount, ctlDepth]
  | done a =>
      cases stack with
      | nil => simp [step, abortStep] at h
      | cons f s =>
          cases f with
          | seq k n => simp [step, abortStep, tau] at h
          | call saved => simp [step, abortStep, tau] at h
          | fw o =>
              simp only [step, abortStep, admin, unwindHeap, hV, reduceCtorEq, if_false,
                Option.some.injEq, Prod.mk.injEq, true_and] at h
              subst h
              refine ⟨by simp [qerase, eraseStack], ?_⟩
              simp [rank, fwCount, ctlDepth]
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          cases hk : heap[k]? with
          | none => simp [hk, toWrong, tau] at h
          | some e =>
              simp only [hk] at h
              split at h
              · split at h <;> simp [tau] at h
              · simp [tau] at h
      | fwd n =>
          simp only [step, reqStep] at h
          cases hn : priv[n]? with
          | none => simp [hn, toWrong, tau] at h
          | some c =>
              simp only [hn, cellStep, hV, admin, Option.some.injEq, Prod.mk.injEq,
                true_and] at h
              subst h
              have ⟨hr, hd⟩ := cell_follows (priv := priv) wf.cells hn
              refine ⟨?_, ?_⟩
              · simp only [qerase, eraseStack, Ctl.erase, hr]
                simp [root, hn]
              · have hdn : depth priv (.fwd n) = c.depth := by simp [depth, hn]
                simp only [rank, ctlDepth, fwCount, hdn]
                omega


/-! ## Preservation of well-formedness -/

theorem drop_ok {b : Nat} {regs : List Val} (h : ∀ v ∈ regs, v.Ok b) (m : Nat) :
    ∀ v ∈ regs.drop m, v.Ok b := fun v hv => h v (List.mem_of_mem_drop hv)

theorem cons_ok {b : Nat} {v : Val} {regs : List Val} (hv : v.Ok b) (h : ∀ w ∈ regs, w.Ok b) :
    ∀ w ∈ v :: regs, w.Ok b := by
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact hv
  · exact h w hw

/-- Evaluation keeps well-formedness. -/
theorem wf_eval {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} {l : Option Lab}
    (wf : WF d) (c : Code) (h : evalStep V d c = some (l, d')) : WF d' := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  have keep : ∀ (ctl' : Ctl), ctl'.Ok priv.length → WF ⟨heap, priv, regs, ctl', stack⟩ :=
    fun ctl' hc => ⟨wf.regs, wf.heap, wf.stack, hc, wf.cells⟩
  have wrong : WF ⟨heap, priv, regs, .done .wrong, stack⟩ := keep _ trivial
  cases c with
  | ret x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          exact ⟨hrs, wf.heap, wf.stack, hv, wf.cells⟩
  | lit n =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ trivial
  | seq e k =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨wf.regs, wf.heap, fun f hf => ?_, trivial, wf.cells⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · trivial
      · exact wf.stack f hf
  | case x l r =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          cases v with
          | inl w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨cons_ok hv hrs, wf.heap, wf.stack, trivial, wf.cells⟩
          | inr w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨cons_ok hv hrs, wf.heap, wf.stack, trivial, wf.cells⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | split x k =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          cases v with
          | pair a b =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨cons_ok hv.2 (cons_ok hv.1 hrs), wf.heap, wf.stack, trivial, wf.cells⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | inl x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          exact ⟨hrs, wf.heap, wf.stack, hv, wf.cells⟩
  | emit n =>
      simp only [evalStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ trivial
  | make f g cap fOk dOk =>
      simp only [evalStep] at h
      cases ht : takeMany V.share cap regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨env, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨henv, hrs⟩ := takeMany_ok wf.regs ht
          refine ⟨hrs, fun e he => ?_, wf.stack, trivial, wf.cells⟩
          rcases List.mem_append.1 he with he | he
          · exact wf.heap e he
          · rw [List.mem_singleton.1 he]; exact henv
  | fwd x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          cases v with
          | own o =>
              simp only [ht, tau, fwdHeap, hV, reduceCtorEq, if_false, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have le : priv.length ≤ (priv ++ [newCell heap priv o]).length := by simp
              refine ⟨fun w hw => Val.Ok.mono le (hrs w hw),
                fun e he w hw => Val.Ok.mono le (wf.heap e he w hw),
                fun f hf => Frame.Ok.mono le (wf.stack f hf), ?_, fun c hc => ?_⟩
              · show priv.length < (priv ++ [newCell heap priv o]).length
                simp
              · rcases List.mem_append.1 hc with hc | hc
                · exact (wf.cells c hc).snoc _
                · rw [List.mem_singleton.1 hc]; exact newCell_ok heap hv
          | _ =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hrs, wf.heap, wf.stack, hv, wf.cells⟩
  | req p x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_ok wf.regs ht
          cases v with
          | own o =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hrs, wf.heap, wf.stack, hv, wf.cells⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | close x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · rename_i e hk
          simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨wf.regs, heap_set_ok wf.heap hk rfl, wf.stack, trivial, wf.cells⟩
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | gen x =>
      simp only [evalStep] at h
      repeat' split at h
      all_goals first
        | (simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨-, rfl⟩ := h
           exact keep _ trivial)
        | (simp [toWrong, tau] at h; exact h.2 ▸ wrong)
  | rekey x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · split at h
          · rename_i e hk
            simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact ⟨wf.regs, heap_set_ok wf.heap hk rfl, wf.stack, trivial, wf.cells⟩
          · simp [toWrong, tau] at h; exact h.2 ▸ wrong
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | refuse =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ trivial
  | fault fp =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ trivial
  | loop =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact wf


/-- Every step of a reference variant keeps well-formedness (M0 and M1, preservation part). -/
theorem wf_step {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} {l : Option Lab}
    (wf : WF d) (h : step V d = some (l, d')) : WF d' := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  have tail : ∀ {f : Frame} {s : List Frame}, stack = f :: s → ∀ g ∈ s, g.Ok priv.length :=
    fun hs g hg => wf.stack g (hs ▸ List.mem_cons_of_mem _ hg)
  cases ctl with
  | eval c => exact wf_eval hV wf c h
  | val v =>
      cases hs : stack with
      | nil => simp [step, retStep, hs] at h
      | cons f s =>
          have hf : f.Ok priv.length := wf.stack f (hs ▸ List.mem_cons_self)
          cases f with
          | seq k n =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨cons_ok wf.ctl (drop_ok wf.regs _), wf.heap, tail hs, trivial, wf.cells⟩
          | call saved =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hf, wf.heap, tail hs, wf.ctl, wf.cells⟩
          | fw o =>
              simp only [step, retStep, hs, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨wf.regs, wf.heap, tail hs, wf.ctl, wf.cells⟩
  | done a =>
      cases hs : stack with
      | nil => simp [step, abortStep, hs] at h
      | cons f s =>
          cases f with
          | seq k n =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨wf.regs, wf.heap, tail hs, trivial, wf.cells⟩
          | call saved =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨wf.regs, wf.heap, tail hs, trivial, wf.cells⟩
          | fw o =>
              simp only [step, abortStep, hs, admin, unwindHeap, hV, reduceCtorEq, if_false,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨wf.regs, wf.heap, tail hs, trivial, wf.cells⟩
  | req p o =>
      have keep : ∀ (ctl' : Ctl), ctl'.Ok priv.length → WF ⟨heap, priv, regs, ctl', stack⟩ :=
        fun ctl' hc => ⟨wf.regs, wf.heap, wf.stack, hc, wf.cells⟩
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          cases hk : heap[k]? with
          | none =>
              simp only [hk, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ trivial
          | some e =>
              simp only [hk] at h
              have he : ∀ v ∈ e.env, v.Ok priv.length := wf.heap e (List.mem_of_getElem? hk)
              split at h
              · split at h
                · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  refine ⟨cons_ok trivial he, heap_set_ok wf.heap hk rfl, fun f hf => ?_, trivial,
                    wf.cells⟩
                  rcases List.mem_cons.1 hf with rfl | hf
                  · exact wf.regs
                  · exact wf.stack f hf
                · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  exact keep _ ⟨trivial, trivial⟩
              · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                exact keep _ ⟨trivial, trivial⟩
      | fwd n =>
          simp only [step, reqStep] at h
          cases hn : priv[n]? with
          | none =>
              simp only [hn, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ trivial
          | some c =>
              simp only [hn, cellStep, hV, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have hnl : n < priv.length := (List.getElem?_eq_some_iff.1 hn).1
              have hc := wf.cells c (List.mem_of_getElem? hn)
              have ht : c.target.Ok priv.length := by
                unfold Cell.Ok at hc
                revert hc
                cases c.target with
                | ord => exact fun _ => trivial
                | fwd m => exact fun ⟨_, hm, _⟩ => (List.getElem?_eq_some_iff.1 hm).1
              refine ⟨wf.regs, wf.heap, fun f hf => ?_, ht, wf.cells⟩
              rcases List.mem_cons.1 hf with rfl | hf
              · exact hnl
              · exact wf.stack f hf

/-- M0: a configuration halts exactly when its control is a value or an absorbing outcome
and its stack is empty. -/
theorem halt_iff (V : Variant) (d : Cfg) :
    step V d = none ↔ d.stack = [] ∧ ((∃ v, d.ctl = .val v) ∨ ∃ a, d.ctl = .done a) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c =>
      simp only [step, reduceCtorEq, exists_false, or_self, and_false, iff_false]
      cases c <;> simp only [evalStep] <;> (repeat' split) <;> simp [tau, toWrong]
  | val v =>
      cases stack with
      | nil => simp [step, retStep]
      | cons f s => cases f <;> simp [step, retStep, tau, admin]
  | done a =>
      cases stack with
      | nil => simp [step, abortStep]
      | cons f s => cases f <;> simp [step, abortStep, tau, admin]
  | req p o =>
      simp only [step, reduceCtorEq, exists_false, or_self, and_false, iff_false]
      cases o with
      | ord k =>
          simp only [reqStep]
          split
          · simp [toWrong, tau]
          · split
            · split <;> simp [tau]
            · simp [tau]
      | fwd n =>
          simp only [reqStep]
          split
          · simp [toWrong, tau]
          · simp only [cellStep]
            split <;> (repeat' split) <;> simp [tau, admin]


/-! ## The ranked projection and T1 -/

/-- Well-formed configurations. -/
abbrev Good : Type := {d : Cfg // WF d}

/-- The concrete system: every step on well-formed configurations, administrative steps
labelled `none`. -/
def concrete (V : Variant) : LTS Good (Option Lab) where
  step d l d' := step V d.1 = some (l, d'.1)

/-- The source system: the semantic steps of the same machine. -/
def source (V : Variant) : LTS Cfg Lab where
  step c a c' := step V c = some (some a, c')

/-- The projection: erasure of the underlying configuration. -/
def proj (d : Good) : Cfg := qerase d.1

/-- On the image of `qerase` every step is semantic: the source system is the machine. -/
theorem qerase_not_admin (V : Variant) (d : Cfg) (d' : Cfg) :
    step V (qerase d) ≠ some (none, d') := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  have hstack : ∀ s : List Frame, ∀ o s', eraseStack priv s ≠ .fw o :: s' := by
    intro s
    induction s with
    | nil => intro o s' h; simp [eraseStack] at h
    | cons f s ih =>
        intro o s' h
        cases f with
        | seq k n => simp [eraseStack] at h
        | call saved => simp [eraseStack] at h
        | fw o' => exact ih o s' h
  cases ctl with
  | eval c => exact evalStep_not_admin V _ c.erase d'
  | val v =>
      simp only [step, qerase, Ctl.erase, retStep]
      split
      · simp
      · simp [tau]
      · simp [tau]
      · rename_i o s hs; exact absurd hs (hstack _ _ _)
  | done a =>
      simp only [step, qerase, Ctl.erase, abortStep]
      split
      · simp
      · simp [tau]
      · simp [tau]
      · rename_i o s hs; exact absurd hs (hstack _ _ _)
  | req p o =>
      simp only [step, qerase, Ctl.erase]
      cases hr : root priv o with
      | ord k =>
          simp only [reqStep]
          split
          · simp [toWrong, tau]
          · split
            · split <;> simp [tau]
            · simp [tau]
      | fwd n => simp [reqStep, toWrong, tau]

/-- S1 to S4 premises: `qerase` with `rank` is a ranked projection of the concrete system onto
the source system, for every policy and register discipline of a reference variant. -/
theorem ranked {V : Variant} (hV : V.mode = .reference) :
    Ranked (concrete V) (source V) proj (fun d => rank d.1) where
  admin_proj {d _} h := (admin_erase hV d.2 h).1
  semantic {d d' a} h := by
    have hna : ∀ e, step V d.1 ≠ some (none, e) := by
      intro e he; rw [show step V d.1 = some (some a, d'.1) from h] at he; simp at he
    have := sem_erase hV d.2 hna
    rw [show step V d.1 = some (some a, d'.1) from h] at this
    exact this
  terminal {d} hd := by
    have hnone : step V d.1 = none := by
      cases hs : step V d.1 with
      | none => rfl
      | some q => exact (hd q.1 ⟨q.2, wf_step hV d.2 hs⟩ hs).elim
    intro a c' hc
    have := sem_erase hV d.2 (by intro e he; rw [hnone] at he; simp at he)
    rw [hnone] at this
    change step V (qerase d.1) = _ at hc
    rw [this] at hc
    simp at hc
  deterministic {c c₁ c₂ a b} h₁ h₂ := by
    change step V c = _ at h₁ h₂
    rw [h₁] at h₂
    simp only [Option.some.injEq, Prod.mk.injEq] at h₂
    exact ⟨h₂.1, h₂.2⟩
  admin_rank {d _} h := (admin_erase hV d.2 h).2

/-- The initial configuration of program `K` over heap `F`. -/
def init (F : List Entry) (K : Code) : Cfg := ⟨F, [], [], .eval K, []⟩

/-- A frame heap without cell owners gives a well-formed start. -/
theorem init_wf {F : List Entry} (hF : ∀ e ∈ F, ∀ v ∈ e.env, v.Ok 0) (K : Code) :
    WF (init F K) :=
  ⟨fun _ h => absurd h List.not_mem_nil, hF, fun _ h => absurd h List.not_mem_nil, trivial,
    fun _ h => absurd h List.not_mem_nil⟩

/-- Erasure of a start erases the program and the frame code. -/
theorem qerase_init (F : List Entry) (K : Code) :
    qerase (init F K) = init (F.map (Entry.erase [])) K.erase := rfl

/-- Theorem T1 for the reference machine. For every program `K` (a context whose holes
are marked `fwd x`), every frame heap `F` whose captured environments hold no cell owner
(`hF`) and every policy and register discipline of a reference variant, the run of `K` and
the run of `K.erase` (the holes as `ret x`) correspond: finite runs with the visible word
and the erased endpoint, in both directions; termination; every maximal run finite;
eventually quiet infinite runs, for every loud predicate. -/
theorem eta_obs {V : Variant} (hV : V.mode = .reference) {F : List Entry}
    (hF : ∀ e ∈ F, ∀ v ∈ e.env, v.Ok 0) (K : Code) :
    (∀ {w : List (Option Lab)} {e : Good}, (concrete V).Path w ⟨init F K, init_wf hF K⟩ e →
      (source V).Path (visible w) (init (F.map (Entry.erase [])) K.erase) (qerase e.1)) ∧
    (∀ {w : List Lab} {c : Cfg}, (source V).Path w (init (F.map (Entry.erase [])) K.erase) c →
      ∃ (w' : List (Option Lab)) (e : Good),
        (concrete V).Path w' ⟨init F K, init_wf hF K⟩ e ∧ visible w' = w ∧ qerase e.1 = c) ∧
    ((∃ (w : List (Option Lab)) (e : Good),
        (concrete V).Path w ⟨init F K, init_wf hF K⟩ e ∧ (concrete V).Terminal e) ↔
      ∃ (w : List Lab) (c : Cfg),
        (source V).Path w (init (F.map (Entry.erase [])) K.erase) c ∧ (source V).Terminal c) ∧
    ((concrete V).MustComplete ⟨init F K, init_wf hF K⟩ ↔
      (source V).MustComplete (init (F.map (Entry.erase [])) K.erase)) ∧
    (∀ loud : Lab → Bool, Diverges (concrete V) (loudAdmin loud) ⟨init F K, init_wf hF K⟩ ↔
      Diverges (source V) loud (init (F.map (Entry.erase [])) K.erase)) := by
  have H := ranked hV
  have hp : proj ⟨init F K, init_wf hF K⟩ = init (F.map (Entry.erase [])) K.erase := rfl
  obtain ⟨fwd, back⟩ := finite_run_corresponds H ⟨init F K, init_wf hF K⟩
  refine ⟨fun path => hp ▸ fwd path, fun path => back (hp ▸ path), ?_, ?_, fun loud => ?_⟩
  · rw [terminal_corresponds H, hp]
  · rw [mustComplete_iff H, hp]
  · rw [diverges_iff H, hp]

/-! ## Fuelled runs -/

namespace Examples

/-- Run with fuel, collecting the public events. The pins of `OnceEtaExamples` and the lemmas of
`OnceTree` read runs through it. -/
def runT (V : Variant) : Nat → Cfg → List Nat → Cfg × List Nat
  | 0, d, w => (d, w)
  | n + 1, d, w =>
      match step V d with
      | none => (d, w)
      | some (some (.emit e), d') => runT V n d' (w ++ [e])
      | some (_, d') => runT V n d' w

end Examples

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.Policy.strand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Policy.strand

/-- info: 'Minerva.Affect.OnceEta.Policy.toFault' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Policy.toFault

/-- info: 'Minerva.Affect.OnceEta.strand_admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.strand_admits

/-- info: 'Minerva.Affect.OnceEta.take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.take

/-- info: 'Minerva.Affect.OnceEta.root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.root

/-- info: 'Minerva.Affect.OnceEta.evalStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.evalStep

/-- info: 'Minerva.Affect.OnceEta.retStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.retStep

/-- info: 'Minerva.Affect.OnceEta.abortStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.abortStep

/-- info: 'Minerva.Affect.OnceEta.cellStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.cellStep

/-- info: 'Minerva.Affect.OnceEta.reqStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.reqStep

/-- info: 'Minerva.Affect.OnceEta.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step

/-- info: 'Minerva.Affect.OnceEta.Val.erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Val.erase

/-- info: 'Minerva.Affect.OnceEta.Code.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Code.erase

/-- info: 'Minerva.Affect.OnceEta.eraseStack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.eraseStack

/-- info: 'Minerva.Affect.OnceEta.qerase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.qerase

/-- info: 'Minerva.Affect.OnceEta.owned_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.owned_erase

/-- info: 'Minerva.Affect.OnceEta.root_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.root_nil

/-- info: 'Minerva.Affect.OnceEta.erase_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.erase_nil

/-- info: 'Minerva.Affect.OnceEta.take_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.take_erase

/-- info: 'Minerva.Affect.OnceEta.takeMany_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.takeMany_erase

/-- info: 'Minerva.Affect.OnceEta.openKeys_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.openKeys_erase

/-- info: 'Minerva.Affect.OnceEta.labelsOf_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.labelsOf_erase

/-- info: 'Minerva.Affect.OnceEta.body_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.body_erase

/-- info: 'Minerva.Affect.OnceEta.live_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.live_erase

/-- info: 'Minerva.Affect.OnceEta.env_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.env_erase

/-- info: 'Minerva.Affect.OnceEta.consume_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.consume_erase

/-- info: 'Minerva.Affect.OnceEta.guard_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.guard_erase

/-- info: 'Minerva.Affect.OnceEta.Cell.Ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cell.Ok

/-- info: 'Minerva.Affect.OnceEta.WF' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.WF

/-- info: 'Minerva.Affect.OnceEta.Owner.Ok.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Owner.Ok.mono

/-- info: 'Minerva.Affect.OnceEta.Val.Ok.mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Val.Ok.mono

/-- info: 'Minerva.Affect.OnceEta.Frame.Ok.mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Frame.Ok.mono

/-- info: 'Minerva.Affect.OnceEta.root_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.root_snoc

/-- info: 'Minerva.Affect.OnceEta.depth_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.depth_snoc

/-- info: 'Minerva.Affect.OnceEta.erase_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.erase_snoc

/-- info: 'Minerva.Affect.OnceEta.map_erase_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.map_erase_snoc

/-- info: 'Minerva.Affect.OnceEta.heap_erase_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.heap_erase_snoc

/-- info: 'Minerva.Affect.OnceEta.stack_erase_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.stack_erase_snoc

/-- info: 'Minerva.Affect.OnceEta.Cell.Ok.snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cell.Ok.snoc

/-- info: 'Minerva.Affect.OnceEta.newCell_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.newCell_ok

/-- info: 'Minerva.Affect.OnceEta.root_new' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.root_new

/-- info: 'Minerva.Affect.OnceEta.take_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.take_ok

/-- info: 'Minerva.Affect.OnceEta.takeMany_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.takeMany_ok

/-- info: 'Minerva.Affect.OnceEta.heap_set_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.heap_set_ok

/-- info: 'Minerva.Affect.OnceEta.evalStep_not_admin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.evalStep_not_admin

/-- info: 'Minerva.Affect.OnceEta.qerase_regs_get' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.qerase_regs_get

/-- info: 'Minerva.Affect.OnceEta.eval_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.eval_erase

/-- info: 'Minerva.Affect.OnceEta.sem_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.sem_erase

/-- info: 'Minerva.Affect.OnceEta.rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.rank

/-- info: 'Minerva.Affect.OnceEta.cell_follows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.cell_follows

/-- info: 'Minerva.Affect.OnceEta.admin_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.admin_erase

/-- info: 'Minerva.Affect.OnceEta.drop_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.drop_ok

/-- info: 'Minerva.Affect.OnceEta.cons_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.cons_ok

/-- info: 'Minerva.Affect.OnceEta.wf_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.wf_eval

/-- info: 'Minerva.Affect.OnceEta.wf_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.wf_step

/-- info: 'Minerva.Affect.OnceEta.halt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.halt_iff

/-- info: 'Minerva.Affect.OnceEta.concrete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.concrete

/-- info: 'Minerva.Affect.OnceEta.source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.source

/-- info: 'Minerva.Affect.OnceEta.proj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.proj

/-- info: 'Minerva.Affect.OnceEta.qerase_not_admin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.qerase_not_admin

/-- info: 'Minerva.Affect.OnceEta.ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.ranked

/-- info: 'Minerva.Affect.OnceEta.init' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.init

/-- info: 'Minerva.Affect.OnceEta.init_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.init_wf

/-- info: 'Minerva.Affect.OnceEta.qerase_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.qerase_init

/-- info: 'Minerva.Affect.OnceEta.eta_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.eta_obs

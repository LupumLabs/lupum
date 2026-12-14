import Fragment
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Exhaustive comparison of the parser with a grammar enumerator

`Fragment.lean`'s parser against an enumerator written from the grammar rules
(`DTail` and the rest), which never looks at an input stream. Nothing here is a
proof; `Final.lean` and the files it imports hold the theorems. Run with `search <mode> <M> <W>`.

* `all`: `body` on every stream of at most `W` token trees over the alphabet
  `true`, `x`, `!`, `&&`, `||`, `if`, `else` and the four group kinds.
* `blk`: `body` on `C(g)` for every such `g` of at most `W` token trees.
* `spc`: as `all`, with `&`, `|` and `!` single tokens of either spacing.
* `gram`: every derivable body of at most `W + 1` token trees, and every stream
  `edits` makes from one: delete one token; insert, before a token or at the end of
  a stream, a one-token letter (`true`, `x`, `!`, `if`, `else`) or an empty group of
  any kind; replace one token by a one-token letter; the same inside any group.
  `&&` and `||` are not inserted, and no token is replaced by a group.

For each stream: acceptance and tree against the enumerator (soundness,
completeness, uniqueness), the depth refusal and its token against the prefix
relation of `Prefix.lean` (here by backtracking over all splits, for streams of
size at most `pw`), the instrumented parser
against the parser, frames against `7 M`, tree height against `4 M`, steps
against `6 size + 4` (reported, not checked), and `leadsAll` against `leadsN`.
-/

namespace VavFragment

/-! ## Equality and hashing (executable only) -/

partial def Tok.beq : Tok → Tok → Bool
  | .ident a, .ident b => a == b
  | .punct a j, .punct b k => a == b && j == k
  | .lit a, .lit b => a == b
  | .group d g, .group e h => d == e && g.length == h.length && (g.zip h).all fun (x, y) => x.beq y
  | _, _ => false

instance : BEq Tok := ⟨Tok.beq⟩

partial def Tok.hsh : Tok → UInt64
  | .ident w => mixHash 1 (hash w)
  | .punct c j => mixHash 2 (mixHash (hash c) (hash j))
  | .lit b => mixHash 3 (hash b)
  | .group d g => mixHash 4 (g.foldl (fun h t => mixHash h t.hsh) (hash d))

instance : Hashable Tok := ⟨Tok.hsh⟩

partial def Expr.beq : Expr → Expr → Bool
  | .lit a, .lit b => a == b
  | .name a, .name b => a == b
  | .not n a, .not m b => n == m && a.beq b
  | .and as, .and bs | .or as, .or bs =>
    as.length == bs.length && (as.zip bs).all fun (x, y) => x.beq y
  | .ite cs o, .ite ds p =>
    cs.length == ds.length && o.beq p &&
      (cs.zip ds).all fun ((a, b), (c, d)) => a.beq c && b.beq d
  | .group a, .group b => a.beq b
  | .block a, .block b => a.beq b
  | _, _ => false

instance : BEq Expr := ⟨Expr.beq⟩

def Err.same : Err → Err → Bool
  | .depth t, .depth u => t == u
  | .unsupported, .unsupported | .fuel, .fuel => true
  | _, _ => false

partial def Expr.height : Expr → Nat
  | .lit _ | .name _ => 1
  | .not _ e | .group e | .block e => e.height + 1
  | .and es | .or es => es.foldl (fun m e => max m e.height) 0 + 1
  | .ite cs o =>
    cs.foldl (fun m (c, t) => max m (max c.height t.height)) o.height + 1

partial def showTok : Tok → String
  | .ident w =>
    if w = wIf then "if" else if w = wElse then "else" else if w = wTrue then "true"
    else if w = wFalse then "false" else match w with
      | .id n => s!"x{n}"
      | .res i => reservedWords.getD i.val "?"
  | .punct c j =>
    (match c with
      | .bang => "!" | .amp => "&" | .pipe => "|" | .hash => "#" | .colon => ":"
      | .comma => "," | .minus => "-" | .gt => ">" | .eq => "=" | .other => "?") ++
    (if j then "J" else "")
  | .lit b => s!"lit{b}"
  | .group d g =>
    let (o, c) := match d with
      | .paren => ("P(", ")") | .bracket => ("B(", ")") | .brace => ("C(", ")")
      | .none => ("N(", ")")
    o ++ " ".intercalate (g.map showTok) ++ c

def showToks (ts : List Tok) : String := " ".intercalate (ts.map showTok)

/-! ## The alphabet -/

def x0 : Tok := .ident (.id 0)
def delims : List Delim := [.paren, .bracket, .brace, .none]

/-- Letters of one token tree each, and of two (`&&`, `||`). -/
structure Alphabet where
  one : List Tok
  two : List (List Tok)
  ops : List Bool
  bang : List Bool

def alphaA : Alphabet :=
  { one := [.ident wTrue, x0, .punct .bang false, .ident wIf, .ident wElse],
    two := [andOp false, orOp false], ops := [false], bang := [false] }

def alphaB : Alphabet :=
  { one := [.ident wTrue, x0, .ident wIf, .ident wElse,
            .punct .bang false, .punct .bang true, .punct .amp false, .punct .amp true,
            .punct .pipe false, .punct .pipe true],
    two := [], ops := [false, true], bang := [false, true] }

/-- Fold over every stream of exactly `n` token trees. -/
partial def foldStreams {σ : Type} (A : Alphabet) (n : Nat) (acc : σ)
    (f : σ → List Tok → σ) : σ :=
  if n = 0 then f acc [] else
  let acc := A.one.foldl (fun acc t => foldStreams A (n - 1) acc (fun a r => f a (t :: r))) acc
  let acc := if n ≥ 2 then
      A.two.foldl (fun acc p => foldStreams A (n - 2) acc (fun a r => f a (p ++ r))) acc
    else acc
  (List.range n).foldl (fun acc k =>
    delims.foldl (fun acc δ =>
      foldStreams A k acc (fun a g =>
        foldStreams A (n - 1 - k) a (fun a r => f a (.group δ g :: r)))) acc) acc

/-! ## The enumerator: derivations by level and size, from the rules alone -/

abbrev Tab (α : Type) := Array (Array (Array α))

structure Tables where
  atom : Tab (List Tok × Expr)
  unary : Tab (List Tok × Expr)
  conj : Tab (List Tok × List Expr)
  ors : Tab (List Tok × List (List Expr))
  expr : Tab (List Tok × Expr)
  tail : Tab (List Tok × Expr)
  ite : Tab (List Tok × List (Expr × Expr) × Expr)
  hblock : Tab (Tok × Expr)

def get {α} (t : Tab α) (d s : Nat) : Array α := (t.getD d #[]).getD s #[]

def put {α} (t : Tab α) (d s : Nat) (v : Array α) : Tab α :=
  t.modify d fun row => row.set! s v

def emptyTab {α} (M W : Nat) : Tab α := Array.replicate M (Array.replicate (W + 1) #[])

def emptyTables (M W : Nat) : Tables :=
  { atom := emptyTab M W, unary := emptyTab M W, conj := emptyTab M W,
    ors := emptyTab M W, expr := emptyTab M W, tail := emptyTab M W, ite := emptyTab M W,
    hblock := emptyTab M W }

/-- Every derivation of size at most `W` for levels below `M`. -/
def enumerate (A : Alphabet) (M W : Nat) : Tables := Id.run do
  let mut T : Tables := emptyTables M W
  for i in [0:M] do
    let d := M - 1 - i
    for s in [1:W + 1] do
      -- DAtom
      let mut atoms : Array (List Tok × Expr) := #[]
      if s = 1 then
        -- Only the alphabet's leaves, so that derivable streams are alphabet streams.
        if A.one.contains (.ident wTrue) then atoms := atoms.push ([.ident wTrue], .lit true)
        if A.one.contains (.ident wFalse) then atoms := atoms.push ([.ident wFalse], .lit false)
        if A.one.contains x0 then atoms := atoms.push ([x0], .name (.id 0))
      if d + 1 < M then
        for (g, e) in get T.expr (d + 1) (s - 1) do
          atoms := atoms.push ([.group .paren g], .group e)
          atoms := atoms.push ([.group .none g], .group e)
        for (g, e) in get T.tail (d + 1) (s - 1) do
          atoms := atoms.push ([.group .brace g], .block e)
        for (ts, cs, o) in get T.ite (d + 1) (s - 1) do
          atoms := atoms.push (.ident wIf :: ts, .ite cs o)
      T := { T with atom := put T.atom d s atoms }
      -- DHBlock
      let mut hb : Array (Tok × Expr) := #[]
      for (g, e) in get T.tail d (s - 1) do
        hb := hb.push (.group .brace g, e)
      for (t, e) in get T.hblock d (s - 1) do
        hb := hb.push (.group .none [t], e)
      T := { T with hblock := put T.hblock d s hb }
      -- DIf (after the first `if`)
      let mut it : Array (List Tok × List (Expr × Expr) × Expr) := #[]
      for sc in [1:s] do
        for st in [1:s] do
          if sc + st + 2 ≤ s then
            let st' := s - sc - st - 1
            for (c, ce) in get T.expr d sc do
              for (t, te) in get T.hblock d st do
                for (t', oe) in get T.hblock d st' do
                  it := it.push (c ++ t :: .ident wElse :: [t'], [(ce, te)], oe)
          if sc + st + 3 ≤ s then
            let sr := s - sc - st - 2
            for (c, ce) in get T.expr d sc do
              for (t, te) in get T.hblock d st do
                for (ts, cs, o) in get T.ite d sr do
                  it := it.push (c ++ t :: .ident wElse :: .ident wIf :: ts, (ce, te) :: cs, o)
      T := { T with ite := put T.ite d s it }
      -- DUnary
      let mut un : Array (List Tok × Expr) := get T.atom d s
      for k in [1:s] do
        let sp := (List.range k).foldl (fun acc _ => acc.flatMap fun l => A.bang.map (· :: l)) [[]]
        for ss in sp do
          for (ts, e) in get T.atom d (s - k) do
            un := un.push (bangOps ss ++ ts, .not ss.length e)
      T := { T with unary := put T.unary d s un }
      -- DConj
      let mut cj : Array (List Tok × List Expr) := (get T.unary d s).map fun (u, e) => (u, [e])
      for a in [1:s] do
        if a + 3 ≤ s then
          for (u, e) in get T.unary d a do
            for sp in A.ops do
              for (ts, es) in get T.conj d (s - a - 2) do
                cj := cj.push (u ++ andOp sp ++ ts, e :: es)
      T := { T with conj := put T.conj d s cj }
      -- DOr
      let mut os : Array (List Tok × List (List Expr)) := (get T.conj d s).map fun (c, es) => (c, [es])
      for a in [1:s] do
        if a + 3 ≤ s then
          for (c, es) in get T.conj d a do
            for sp in A.ops do
              for (ts, ess) in get T.ors d (s - a - 2) do
                os := os.push (c ++ orOp sp ++ ts, es :: ess)
      T := { T with ors := put T.ors d s os }
      -- DExpr
      let ex := (get T.ors d s).map fun (ts, ess) => (ts, chain .or (ess.map (chain .and)))
      T := { T with expr := put T.expr d s ex }
      -- DTail
      let mut tl : Array (List Tok × Expr) := #[]
      for (ts, a) in get T.atom d s do
        if leadsSpec ts a then tl := tl.push (ts, a)
      for (ts, e) in get T.expr d s do
        if !leadsSpec ts (lead e) then tl := tl.push (ts, e)
      T := { T with tail := put T.tail d s tl }
  return T

open Std

/-- Streams to their derived trees, for one nonterminal and level. -/
def index (rows : Array (Array (List Tok × Expr))) : HashMap (List Tok) (List Expr) :=
  rows.foldl (fun m row => row.foldl (fun m (ts, e) =>
    m.insert ts (e :: m.getD ts [])) m) {}

structure Maps where
  body : HashMap (List Tok) (List Expr)
  unary : Array (HashMap (List Tok) (List Expr))
  expr : Array (HashMap (List Tok) (List Expr))
  hblock : Array (HashMap (List Tok) (List Expr))

def maps (T : Tables) (M : Nat) : Maps :=
  let hb := fun d => (T.hblock.getD d #[]).map fun row => row.map fun (t, e) => ([t], e)
  { body := index (hb 0),
    unary := (List.range M).toArray.map fun d => index (T.unary.getD d #[]),
    expr := (List.range M).toArray.map fun d => index (T.expr.getD d #[]),
    hblock := (List.range M).toArray.map fun d => index (hb d) }

/-! ## The prefix relation `PBody`, by backtracking over every split -/

def splits (ts : List Tok) : List (List Tok × List Tok) :=
  (List.range (ts.length + 1)).map fun i => (ts.take i, ts.drop i)

def isNestStart : Tok → Bool
  | .group .paren _ | .group .none _ | .group .brace _ => true
  | .ident w => decide (w = wIf)
  | _ => false

def opPrefix (A : Alphabet) (ts : List Tok) : List (List Tok) :=
  (A.ops.flatMap fun s => [andOp s, orOp s]).filterMap fun op =>
    if ts.take 2 == op then some (ts.drop 2) else none

section Prefix
variable (A : Alphabet) (M : Nat) (Z : Maps)

def dUnary (d : Nat) (u : List Tok) : List Expr := (Z.unary.getD d {}).getD u []
def dExpr (d : Nat) (c : List Tok) : Bool := ((Z.expr.getD d {}).getD c []).length > 0
def dHBlock (d : Nat) (t : Tok) : Bool := ((Z.hblock.getD d {}).getD [t] []).length > 0

mutual
/-- Tokens at which a derivation prefix needs level `M` (the `PAtom.lim` token). -/
partial def pAtom (d : Nat) : List Tok → List Tok
  | [] => []
  | t :: rest =>
    (if M ≤ d + 1 && isNestStart t then [t] else []) ++
    (if d + 1 < M then match t with
      | .group .paren g | .group .none g => pExpr (d + 1) g
      | .group .brace g => pTail (d + 1) g
      | .ident w => if w = wIf then pIf (d + 1) rest else []
      | _ => []
     else [])

partial def pUnary (d : Nat) (ts : List Tok) : List Tok :=
  (splits ts).flatMap fun (b, r) =>
    if b.all (fun t => match t with | .punct .bang _ => true | _ => false) then pAtom d r else []

partial def pSeq (d : Nat) (ts : List Tok) : List Tok :=
  (opPrefix A ts).flatMap fun r =>
    pUnary d r ++ (splits r).flatMap fun (u, r') =>
      if (dUnary Z d u).length > 0 then pSeq d r' else []

partial def pExpr (d : Nat) (ts : List Tok) : List Tok :=
  pUnary d ts ++ (splits ts).flatMap fun (u, r) =>
    if (dUnary Z d u).length > 0 then pSeq d r else []

partial def pTail (d : Nat) (ts : List Tok) : List Tok :=
  pUnary d ts ++ (splits ts).flatMap fun (u, r) =>
    if (dUnary Z d u).any (fun a => !leadsSpec ts a) then pSeq d r else []

partial def pHBlock (d : Nat) : Tok → List Tok
  | .group .brace g => pTail d g
  | .group .none [t] => pHBlock d t
  | _ => []

partial def pIf (d : Nat) (ts : List Tok) : List Tok :=
  pExpr d ts ++ (splits ts).flatMap fun (c, r) => if !dExpr Z d c then [] else match r with
    | t :: rest => pHBlock d t ++ (if !dHBlock Z d t then [] else match rest with
      | .ident w :: .ident w' :: r'' => if w = wElse && w' = wIf then pIf d r'' else []
      | .ident w :: t' :: _ => if w = wElse && !isIfTok t' then pHBlock d t' else []
      | _ => [])
    | [] => []
where isIfTok : Tok → Bool
  | .ident w => decide (w = wIf)
  | _ => false
end

def pBody : List Tok → List Tok
  | t :: _ => pHBlock A M Z 0 t
  | [] => []

end Prefix

/-! ## The comparison -/

structure Stats where
  streams : Nat := 0
  accepted : Nat := 0
  depth : Nat := 0
  unsupported : Nat := 0
  fuel : Nat := 0
  bad : Nat := 0
  firstBad : String := ""
  pChecked : Nat := 0
  maxPeak : Nat := 0
  maxPeakAt : String := ""
  maxHeight : Nat := 0
  maxStepsOver : Int := -1000000
  stepsAt : String := ""
  leadsDiff : Nat := 0
  leadsAt : String := ""
  t7bad : Nat := 0

def Stats.flag (st : Stats) (msg : String) : Stats :=
  { st with bad := st.bad + 1, firstBad := if st.bad = 0 then msg else st.firstBad }

def check (A : Alphabet) (M : Nat) (Z : Maps) (pw : Nat) (st : Stats) (ts : List Tok) : Stats :=
  let st := { st with streams := st.streams + 1 }
  let r := body leadsN M ts
  let ri := bodyI leadsN M (fuel ts) ts
  let derived := Z.body.getD ts []
  let st := if derived.length > 1 then st.flag s!"ambiguous: {showToks ts}" else st
  let st := match r with
    | .ok e =>
      let st := { st with accepted := st.accepted + 1, maxHeight := max st.maxHeight e.height }
      let st := if derived == [e] then st else st.flag s!"unsound or wrong tree: {showToks ts}"
      if e.height ≤ 4 * M then st else st.flag s!"height: {showToks ts}"
    | .error (.depth _) =>
      let st := { st with depth := st.depth + 1 }
      let st := if derived.isEmpty then st else st.flag s!"depth refusal of derivable: {showToks ts}"
      -- T7: a depth refusal needs M ≤ (nest ts - 1) + ifs ts.
      if M + 1 ≤ nest ts + ifs ts then st else { st with t7bad := st.t7bad + 1 }
    | .error .unsupported =>
      let st := { st with unsupported := st.unsupported + 1 }
      if derived.isEmpty then st else st.flag s!"incomplete: {showToks ts}"
    | .error .fuel => { st with fuel := st.fuel + 1 }.flag s!"fuel: {showToks ts}"
  let st := if size ts ≤ pw then
      let p := pBody A M Z ts
      let ok := match r with
        | .error (.depth t) => !p.isEmpty && p.all (· == t)
        | _ => p.isEmpty
      let st := { st with pChecked := st.pChecked + 1 }
      if ok then st else st.flag s!"prefix relation: {showToks ts} p={p.map showTok}"
    else st
  let same := match r, ri.res with
    | .ok e, .ok (e', []) => e == e'
    | .error k, .error k' => k.same k'
    | _, _ => false
  let st := if same then st else st.flag s!"instrumented differs: {showToks ts}"
  let st := if ri.peak > st.maxPeak then { st with maxPeak := ri.peak, maxPeakAt := showToks ts } else st
  let st := if ri.peak ≤ 7 * M then st else st.flag s!"frames: {showToks ts}"
  let over : Int := (ri.steps : Int) - (6 * size ts + 4 : Nat)
  let st := if over > st.maxStepsOver then { st with maxStepsOver := over, stepsAt := showToks ts } else st
  let ra := body leadsAll M ts
  let differ := match r, ra with
    | .ok e, .ok e' => !(e == e')
    | .error k, .error k' => !k.same k'
    | _, _ => true
  if differ then
    { st with leadsDiff := st.leadsDiff + 1,
              leadsAt := if st.leadsDiff = 0 then showToks ts else st.leadsAt }
  else st

def report (label : String) (M W : Nat) (st : Stats) (derivable : Nat) : String :=
  s!"{label} M={M} W={W}: streams={st.streams} accepted={st.accepted} derivable={derivable} " ++
  s!"depth={st.depth} unsupported={st.unsupported} fuel={st.fuel} prefixChecked={st.pChecked} " ++
  s!"bad={st.bad} {st.firstBad}\n  maxPeak={st.maxPeak} (bound {7 * M}) at {st.maxPeakAt}\n" ++
  s!"  maxHeight={st.maxHeight} (bound {4 * M}); max steps-(6 size+4)={st.maxStepsOver} at {st.stepsAt}\n" ++
  s!"  leadsAll differs from leadsN on {st.leadsDiff} streams, first {st.leadsAt}; T7 violations={st.t7bad}"

/-- Distinct derivable bodies of size at most `W`, each with one tree. -/
def derivableBodies (Z : Maps) (W : Nat) : Nat :=
  Z.body.fold (fun n ts _ => if size ts ≤ W then n + 1 else n) 0

/-- Distinct derivable bodies `C(g)` of size at most `W`. -/
def braceBodies (Z : Maps) (W : Nat) : Nat :=
  Z.body.fold (fun n ts _ => match ts with
    | [.group .brace _] => if size ts ≤ W then n + 1 else n
    | _ => n) 0

/-- The edits of `gram`: delete a token; insert a one-token letter or an empty group before a
token or at the end; replace a token by a one-token letter; recursively inside groups. -/
partial def edits (A : Alphabet) : List Tok → List (List Tok)
  | [] => A.one.map ([·]) ++ delims.map fun δ => [.group δ []]
  | t :: ts =>
    let here := ts :: (A.one.map (· :: t :: ts)) ++ (A.one.map (· :: ts)) ++
      (delims.map fun δ => .group δ [] :: t :: ts)
    let inside := match t with
      | .group δ g => (edits A g).map fun g' => .group δ g' :: ts
      | _ => []
    here ++ inside ++ (edits A ts).map (t :: ·)

/-- `x && if x C(..) else C(x)` nested `k` times, ending in `x && if`: the deepest frames. -/
def frameTail : Nat → List Tok
  | 0 => [x0] ++ andOp false ++ [.ident wIf]
  | k + 1 => [x0] ++ andOp false ++ [.ident wIf, x0, .group .brace (frameTail k), .ident wElse,
      .group .brace [x0]]

/-- `if if .. x C(x) else C(x) ..`: `k` conditions nested without groups. -/
def ifCond : Nat → List Tok
  | 0 => [x0]
  | k + 1 => [.ident wIf] ++ ifCond k ++ [.group .brace [x0], .ident wElse, .group .brace [x0]]

/-- `!(..) && x || x` nested: a tree of height `4 M` at bound `M`. -/
def heightTail : Nat → List Tok
  | 0 => [.punct .bang false, x0] ++ andOp false ++ [x0] ++ orOp false ++ [x0]
  | k + 1 => [.punct .bang false, .group .paren (heightTail k)] ++ andOp false ++ [x0] ++
      orOp false ++ [x0]

def witnesses (M : Nat) : List (String × List Tok) :=
  [("frames C(frameTail (M-1))", [.group .brace (frameTail (M - 1))]),
   ("height C(heightTail (M-1))", [.group .brace (heightTail (M - 1))]),
   ("ifCond M", [.group .brace (ifCond M)]),
   ("ifCond (M-1)", [.group .brace (ifCond (M - 1))]),
   ("leads counterexample C(N(P(C(x))) || x)",
    [.group .brace ([.group .none [.group .paren [.group .brace [x0]]]] ++ orOp false ++ [x0])])]

end VavFragment

open VavFragment

def main (args : List String) : IO Unit := do
  let mode := args.getD 0 "all"
  let M := (args.getD 1 "2").toNat!
  let W := (args.getD 2 "4").toNat!
  let pw := (args.getD 3 "0").toNat!
  let A := if mode = "spc" then alphaB else alphaA
  -- `blk` streams are `C(g)`, one tree larger than `g`.
  let T := enumerate A M (W + 1)
  let Z := maps T M
  match mode with
  | "all" | "spc" =>
    let mut st : Stats := {}
    for n in [0:W + 1] do
      st := foldStreams A n st (check A M Z pw)
    IO.println (report mode M W st (derivableBodies Z W))
  | "blk" =>
    let mut st : Stats := {}
    for n in [0:W + 1] do
      st := foldStreams A n st fun st g => check A M Z pw st [.group .brace g]
    IO.println (report mode M W st (braceBodies Z (W + 1)))
  | "gram" =>
    let bodies := Z.body.toList.map (·.1)
    let mut seen : Std.HashSet (List Tok) := {}
    let mut st : Stats := {}
    for b in bodies do
      for ts in b :: edits A b do
        if !seen.contains ts then
          seen := seen.insert ts
          if size ts ≤ W + 1 then st := check A M Z pw st ts
    IO.println (report mode M W st (derivableBodies Z (W + 1)))
  | "wit" =>
    -- Witnesses: the deepest frame chain, a flat `if` chain refused for depth with
    -- two nested groups, and the `leads` counterexample, at bound `M`.
    IO.println s!"wit M={M}"
    for (label, ts) in witnesses M do
      let r := bodyI leadsN M (fuel ts) ts
      let ra := bodyI leadsAll M (fuel ts) ts
      let fmt := fun (x : Res Expr) => match x with
        | .ok (e, _) => s!"ok height {e.height}"
        | .error (.depth t) => s!"depth at {showTok t}"
        | .error .unsupported => "unsupported"
        | .error .fuel => "fuel"
      IO.println s!"  {label}: size {size ts}, nest {nest ts}, ifs {ifs ts}; leadsN {fmt r.res}, peak {r.peak} (7M = {7 * M}), steps {r.steps}; leadsAll {fmt ra.res}"
  | _ => IO.println "modes: all, blk, spc, gram, wit"

/-!
# vav fragment parser: the model

A model of the expression core of `vav/src/fragment.rs` on branch
`claude/vav-fragment-parser` (SHA-256 of the file read is in the README).

* Tokens are `proc_macro2` token trees with spans dropped. An identifier is kept
  only by its spelling class (`Word`), punctuation by its character class (`Ch`)
  and spacing, a literal by its byte length.
* The parser mirrors the seven Rust functions `block`, `tail`, `expression`,
  `chains`, `unary`, `atom` and `conditional` one for one; the `else if` loop of
  `conditional` is `clauses`. A Lean self-call of `chains` or `clauses` is a
  Rust loop iteration. `nested` is `Depth::nested`.
* `fuel` decreases at every call, which makes every definition total;
  `Fuel.lean` shows it never runs out at `fuel ts`.
* `L` is the reading of `Expr::leads` in `tail`: `leadsN` is the grammar's
  ("`e` with invisible groups removed"), `leadsAll` is the reading of earlier
  versions of the Rust (every group removed). The current Rust reads `leadsN`.
* The grammar (`DTail` and the rest) is independent of the parser.
* The instrumented copy (`blockI` and the rest) counts native frames of the
  seven functions and parser steps; `Frames.lean` (`sameAt`) shows it computes
  the parser's result.

Core Lean 4.31.0 only.
-/

namespace VavFragment

/-! ## Tokens -/

/-- `RESERVED` of `fragment.rs`, in its (sorted) order. -/
def reservedWords : List String :=
  ["Self", "_", "abstract", "as", "async", "await", "become", "box", "break", "const",
   "continue", "crate", "do", "dyn", "else", "enum", "extern", "false", "final", "fn",
   "for", "if", "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut",
   "override", "priv", "pub", "ref", "return", "self", "static", "struct", "super",
   "trait", "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual",
   "where", "while", "yield"]

/-- An identifier by spelling: exactly the `i`-th word of `RESERVED`, or any other
spelling. Every raw identifier (`r#if`) is `id`, as `RESERVED` holds no `r#` word. -/
inductive Word where
  | res (i : Fin 52)
  | id (n : Nat)
  deriving DecidableEq, Repr, Hashable

def wElse : Word := .res 14
def wFalse : Word := .res 17
def wIf : Word := .res 21
def wTrue : Word := .res 41

/-- Not an `Ident` of the grammar. -/
def Word.reserved : Word → Bool
  | .res _ => true
  | .id _ => false

/-- Punctuation characters the parser compares against; `other` is every other one. -/
inductive Ch where
  | bang | amp | pipe | hash | colon | comma | minus | gt | eq | other
  deriving DecidableEq, Repr, Hashable

inductive Delim where
  | paren | bracket | brace | none
  deriving DecidableEq, Repr, Hashable

inductive Tok where
  | ident (w : Word)
  /-- `joint` is `Spacing::Joint`. -/
  | punct (c : Ch) (joint : Bool)
  /-- A literal of `bytes` bytes. -/
  | lit (bytes : Nat)
  | group (d : Delim) (inner : List Tok)
  deriving Repr

/-- Token trees, as the scan counts them: a group is one plus its stream. -/
def size : List Tok → Nat
  | [] => 0
  | .group _ g :: ts => size g + 1 + size ts
  | _ :: ts => size ts + 1

/-- Group nesting depth, as the scan measures it. -/
def nest : List Tok → Nat
  | [] => 0
  | .group _ g :: ts => max (nest g + 1) (nest ts)
  | _ :: ts => nest ts

/-- `if` tokens at any depth. -/
def ifs : List Tok → Nat
  | [] => 0
  | .ident w :: ts => (if w = wIf then 1 else 0) + ifs ts
  | .group _ g :: ts => ifs g + ifs ts
  | _ :: ts => ifs ts

/-- Every literal at most `B` bytes. -/
def litsOk (B : Nat) : List Tok → Bool
  | [] => true
  | .lit b :: ts => decide (b ≤ B) && litsOk B ts
  | .group _ g :: ts => litsOk B g && litsOk B ts
  | _ :: ts => litsOk B ts

/-- What `bound` (the scan) admits: at most `T` token trees, `G` nested groups and
`B` bytes per literal (`T = 1024`, `G = 32`, `B = 1024` in the Rust). -/
def admitted (T G B : Nat) (ts : List Tok) : Prop :=
  size ts ≤ T ∧ nest ts ≤ G ∧ litsOk B ts = true

/-! ## Syntax trees (`fragment::Expr`, spans dropped; a `Block` is its tail) -/

inductive Expr where
  | lit (b : Bool)
  | name (w : Word)
  /-- `n` is the number of `!` (Rust: one span each, at least one). -/
  | not (n : Nat) (e : Expr)
  | and (es : List Expr)
  | or (es : List Expr)
  /-- Clauses (condition, then-block tail) and the `else` block tail. -/
  | ite (cs : List (Expr × Expr)) (o : Expr)
  | group (e : Expr)
  | block (e : Expr)
  deriving Repr

/-- `chain`: one operand is itself, more are `node`. -/
def chain (node : List Expr → Expr) : List Expr → Expr
  | [e] => e
  | es => node es

/-- The first unary operand of a chain. -/
def lead : Expr → Expr
  | .or (c :: _) => lead c
  | .and (u :: _) => lead u
  | e => e

def isIfOrBlock : Expr → Bool
  | .ite _ _ => true
  | .block _ => true
  | _ => false

/-- Invisible groups enclosing all of `g`, as `unwrap` removes them. -/
def nDepth : List Tok → Nat
  | [.group .none g] => nDepth g + 1
  | _ => 0

def strip : Nat → Expr → Expr
  | 0, a => a
  | k + 1, .group a => strip k a
  | _ + 1, a => a

def stripAll : Expr → Expr
  | .group a => stripAll a
  | a => a

/-- The grammar's reading of `N(g)` leading a tail: `g`, with the invisible groups
that enclose all of it removed, is an `If` or a `Block`. `a` is the tree of `N(g)`. -/
def leadsN (g : List Tok) (a : Expr) : Bool := isIfOrBlock (strip (nDepth g + 1) a)

/-- `Expr::leads` as earlier versions of `fragment.rs` wrote it: every group removed. -/
def leadsAll (_ : List Tok) (a : Expr) : Bool := isIfOrBlock (stripAll a)

/-- A tail beginning with `ts`, whose first atom derives `a`, is that one atom. -/
def leadsSpec : List Tok → Expr → Bool
  | .ident w :: _, _ => decide (w = wIf)
  | .group .brace _ :: _, _ => true
  | .group .none g :: _, a => leadsN g a
  | _, _ => false

/-! ## The grammar, independent of the parser

`D* M d ts x`: the stream `ts` (exactly) derives `x` at level `d` under the bound
`M`. Every rule that adds a level requires the new level to be below `M`. -/

/-- `&&` and `||`: the first punctuation joint, the second of any spacing. -/
def andOp (s : Bool) : List Tok := [.punct .amp true, .punct .amp s]
def orOp (s : Bool) : List Tok := [.punct .pipe true, .punct .pipe s]
def bangOps (ss : List Bool) : List Tok := ss.map (Tok.punct .bang ·)

section Grammar
variable (M : Nat)

mutual
inductive DTail : Nat → List Tok → Expr → Prop
  /-- A tail that begins with `if`, a brace group, or a leading `N(g)` is that atom. -/
  | exc {d ts a} : DAtom d ts a → leadsSpec ts a = true → DTail d ts a
  | expr {d ts e} : DExpr d ts e → leadsSpec ts (lead e) = false → DTail d ts e

/-- `Expr = Conj {"||" Conj}`. -/
inductive DExpr : Nat → List Tok → Expr → Prop
  | mk {d ts ess} : DOr d ts ess → DExpr d ts (chain .or (ess.map (chain .and)))

inductive DOr : Nat → List Tok → List (List Expr) → Prop
  | one {d ts es} : DConj d ts es → DOr d ts [es]
  | cons {d c es ts ess} (s : Bool) : DConj d c es → DOr d ts ess →
      DOr d (c ++ orOp s ++ ts) (es :: ess)

/-- `Conj = Unary {"&&" Unary}`. -/
inductive DConj : Nat → List Tok → List Expr → Prop
  | one {d ts e} : DUnary d ts e → DConj d ts [e]
  | cons {d u e ts es} (s : Bool) : DUnary d u e → DConj d ts es →
      DConj d (u ++ andOp s ++ ts) (e :: es)

/-- `Unary = {"!"} Atom`. -/
inductive DUnary : Nat → List Tok → Expr → Prop
  | atom {d ts e} : DAtom d ts e → DUnary d ts e
  | not {d ss ts e} : ss ≠ [] → DAtom d ts e → DUnary d (bangOps ss ++ ts) (.not ss.length e)

/-- `Atom = "true" | "false" | Ident | P(Expr) | N(Expr) | Block | If`. -/
inductive DAtom : Nat → List Tok → Expr → Prop
  | tt {d} : DAtom d [.ident wTrue] (.lit true)
  | ff {d} : DAtom d [.ident wFalse] (.lit false)
  | name {d w} : w.reserved = false → DAtom d [.ident w] (.name w)
  | paren {d g e} : d + 1 < M → DExpr (d + 1) g e → DAtom d [.group .paren g] (.group e)
  | none {d g e} : d + 1 < M → DExpr (d + 1) g e → DAtom d [.group .none g] (.group e)
  | block {d g e} : d + 1 < M → DTail (d + 1) g e → DAtom d [.group .brace g] (.block e)
  | ite {d ts cs o} : d + 1 < M → DIf (d + 1) ts cs o → DAtom d (.ident wIf :: ts) (.ite cs o)

/-- After the first `if`: `Expr H(Block) {"else" "if" Expr H(Block)} "else" H(Block)`,
all at level `d` (one below the `If`). -/
inductive DIf : Nat → List Tok → List (Expr × Expr) → Expr → Prop
  | last {d c ce t te t' oe} : DExpr d c ce → DHBlock d t te → DHBlock d t' oe →
      DIf d (c ++ t :: .ident wElse :: [t']) [(ce, te)] oe
  | more {d c ce t te ts cs o} : DExpr d c ce → DHBlock d t te → DIf d ts cs o →
      DIf d (c ++ t :: .ident wElse :: .ident wIf :: ts) ((ce, te) :: cs) o

/-- `H(Block)`, `Block = C(Tail)`: the tail at `d`. -/
inductive DHBlock : Nat → Tok → Expr → Prop
  | brace {d g e} : DTail d g e → DHBlock d (.group .brace g) e
  | none {d t e} : DHBlock d t e → DHBlock d (.group .none [t]) e
end

/-- The function body: one `H(Block)` token, its tail at level 0. -/
def DBody (ts : List Tok) (e : Expr) : Prop := ∃ t, ts = [t] ∧ DHBlock M 0 t e

end Grammar

/-! ## The parser -/

/-- `Kind::Depth` reported at token `t` (the `if` of an `If`, the group of a `P`, `N` or
`Block` atom), `Kind::Unsupported(_)`, and fuel exhaustion (model only). -/
inductive Err where
  | depth (t : Tok)
  | unsupported
  | fuel
  deriving Repr

abbrev Res (α : Type) := Except Err (α × List Tok)

/-- `fragment::nested`: `Depth::nested`, refused at the span of `t`. -/
def nested (M d : Nat) (t : Tok) : Except Err Nat :=
  if d + 1 < M then .ok (d + 1) else .error (.depth t)

/-- `unwrap`: remove invisible groups that enclose all of a stream (a loop). -/
def unwrap : List Tok → List Tok
  | [.group .none g] => unwrap g
  | ts => ts

/-- `Cursor::hidden`: the next token with enclosing invisible groups removed, if it is
a group of `δ`: its stream and the rest. -/
def hidden (δ : Delim) : List Tok → Option (List Tok × List Tok)
  | t :: rest =>
    match unwrap [t] with
    | [.group δ' g] => if δ' = δ then some (g, rest) else none
    | _ => none
  | [] => none

/-- The run of `!` in `unary` (a loop): its length and what follows. -/
def bangs : List Tok → Nat × List Tok
  | .punct .bang _ :: ts => ((bangs ts).1 + 1, (bangs ts).2)
  | ts => (0, ts)

/-- `Cursor::word`. -/
def isWord (w : Word) : List Tok → Bool
  | .ident w' :: _ => decide (w' = w)
  | _ => false

section Parser
variable (L : List Tok → Expr → Bool) (M : Nat)

mutual
/-- `block`: `H(C(Tail))`, its tail at `d`; `inner.finish` after the tail. -/
def block : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match hidden .brace ts with
    | none => .error .unsupported
    | some (g, rest) =>
      match tail n d g with
      | .ok (e, []) => .ok (e, rest)
      | .ok (_, _ :: _) => .error .unsupported
      | .error k => .error k

/-- `tail`. A tail that `return`s early leaves what follows to `block`'s finish. -/
def tail : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match ts with
    | .ident w :: _ => if w = wIf then conditional n d ts else expression n d ts
    | .group .brace _ :: _ => atom n d ts
    | .group .none g :: _ =>
      match atom n d ts with
      | .ok (a, rest) => if L g a then .ok (a, rest) else chains n d [] [a] rest
      | .error k => .error k
    | _ => expression n d ts

/-- `expression`: one unary, then `chains`. -/
def expression : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match unary n d ts with
    | .ok (u, rest) => chains n d [] [u] rest
    | .error k => .error k

/-- `chains`: `disjuncts` and `conjuncts`; each self-call is one loop iteration. -/
def chains : Nat → Nat → List Expr → List Expr → List Tok → Res Expr
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, dis, con, ts =>
    match ts with
    | .punct .amp true :: .punct .amp _ :: rest =>
      match unary n d rest with
      | .ok (u, rest') => chains n d dis (con ++ [u]) rest'
      | .error k => .error k
    | .punct .pipe true :: .punct .pipe _ :: rest =>
      match unary n d rest with
      | .ok (u, rest') => chains n d (dis ++ [chain .and con]) [u] rest'
      | .error k => .error k
    | _ => .ok (chain .or (dis ++ [chain .and con]), ts)

/-- `unary`: a run of `!` (a loop), then one atom. -/
def unary : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match atom n d (bangs ts).2 with
    | .ok (a, rest) => .ok (if (bangs ts).1 = 0 then a else .not (bangs ts).1 a, rest)
    | .error k => .error k

/-- `atom`. `nested` is taken before the group's stream is read. -/
def atom : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match ts with
    | .ident w :: rest =>
      if w = wIf then conditional n d ts
      else if w = wTrue then .ok (.lit true, rest)
      else if w = wFalse then .ok (.lit false, rest)
      else if w.reserved then .error .unsupported
      else .ok (.name w, rest)
    | .group δ g :: rest =>
      match δ with
      | .paren | .none =>
        match nested M d (.group δ g) with
        | .error k => .error k
        | .ok d' =>
          match expression n d' g with
          | .ok (e, []) => .ok (.group e, rest)
          | .ok (_, _ :: _) => .error .unsupported
          | .error k => .error k
      | .brace =>
        match nested M d (.group .brace g) with
        | .error k => .error k
        | .ok d' =>
          match block n d' ts with
          | .ok (e, rest') => .ok (.block e, rest')
          | .error k => .error k
      | .bracket => .error .unsupported
    | _ => .error .unsupported

/-- `conditional`: `nested` at entry, then the clause loop one level down. -/
def conditional : Nat → Nat → List Tok → Res Expr
  | 0, _, _ => .error .fuel
  | n + 1, d, ts =>
    match nested M d (ts.headD (.ident wIf)) with
    | .error k => .error k
    | .ok d' => clauses n d' [] ts

/-- The loop of `conditional`; `ts` begins with the `if` found, which is bumped. -/
def clauses : Nat → Nat → List (Expr × Expr) → List Tok → Res Expr
  | 0, _, _, _ => .error .fuel
  | n + 1, d, acc, ts =>
    match expression n d ts.tail with
    | .error k => .error k
    | .ok (c, r1) =>
      match block n d r1 with
      | .error k => .error k
      | .ok (b, r2) =>
        match r2 with
        | .ident w :: r3 =>
          if w = wElse then
            if isWord wIf r3 then clauses n d (acc ++ [(c, b)]) r3
            else
              match block n d r3 with
              | .ok (o, r4) => .ok (.ite (acc ++ [(c, b)]) o, r4)
              | .error k => .error k
          else .error .unsupported
        | _ => .error .unsupported
end

/-- The body as `Function::parse` reads it after the signature: `block` at
`Depth::ROOT`, then `finish`. -/
def bodyF (n : Nat) (ts : List Tok) : Except Err Expr :=
  match block L M n 0 ts with
  | .ok (e, []) => .ok e
  | .ok (_, _ :: _) => .error .unsupported
  | .error k => .error k

end Parser

/-- Fuel that never runs out (`Fuel.lean`, `body_total`). -/
def fuel (ts : List Tok) : Nat := 8 * size ts + 8

/-- The parser: the body of a function item. -/
def body (L : List Tok → Expr → Bool) (M : Nat) (ts : List Tok) : Except Err Expr :=
  bodyF L M (fuel ts) ts

/-! ## The instrumented parser

`fr` is the native frame number of the call (the root `block` is frame 1); a call
to one of the seven functions passes `fr + 1`, a loop iteration passes `fr`.
`peak` is the deepest frame entered, refusals included. `steps` counts calls and
loop iterations of the seven functions, plus one per iteration of the token loops
`bangs`, `unwrap` and `leads`, the last both in `tail` and in `block` (which tests
the finished tail). `leadSteps` counts every group, so it bounds the Rust loop,
which stops at a parenthesis group. -/

structure Run (α : Type) where
  res : Res α
  peak : Nat
  steps : Nat

/-- Iterations of `unwrap` on `[t]` inside `hidden`. -/
def unwrapSteps : List Tok → Nat
  | [.group .none g] => unwrapSteps g + 1
  | _ => 1

def hiddenSteps : List Tok → Nat
  | t :: _ => unwrapSteps [t]
  | [] => 1

/-- Iterations of the `leads` loop. -/
def leadSteps : Expr → Nat
  | .group a => leadSteps a + 1
  | _ => 1

/-- The `leads` iterations `block` spends on a finished tail. -/
def resLead : Res Expr → Nat
  | .ok (e, _) => leadSteps e
  | .error _ => 0

section Instrumented
variable (L : List Tok → Expr → Bool) (M : Nat)

mutual
def blockI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    match hidden .brace ts with
    | none => ⟨.error .unsupported, fr, 1 + hiddenSteps ts⟩
    | some (g, rest) =>
      let r := tailI n (fr + 1) d g
      ⟨match r.res with
        | .ok (e, []) => .ok (e, rest)
        | .ok (_, _ :: _) => .error .unsupported
        | .error k => .error k,
       max fr r.peak, 1 + hiddenSteps ts + r.steps + resLead r.res⟩

def tailI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    match ts with
    | .ident w :: _ =>
      if w = wIf then
        let r := conditionalI n (fr + 1) d ts
        ⟨r.res, max fr r.peak, 1 + r.steps⟩
      else
        let r := expressionI n (fr + 1) d ts
        ⟨r.res, max fr r.peak, 1 + r.steps⟩
    | .group .brace _ :: _ =>
      let r := atomI n (fr + 1) d ts
      ⟨r.res, max fr r.peak, 1 + r.steps⟩
    | .group .none g :: _ =>
      let r := atomI n (fr + 1) d ts
      match r.res with
      | .ok (a, rest) =>
        if L g a then ⟨.ok (a, rest), max fr r.peak, 1 + r.steps + leadSteps a⟩
        else
          let c := chainsI n (fr + 1) d [] [a] rest
          ⟨c.res, max fr (max r.peak c.peak), 1 + r.steps + leadSteps a + c.steps⟩
      | .error k => ⟨.error k, max fr r.peak, 1 + r.steps⟩
    | _ =>
      let r := expressionI n (fr + 1) d ts
      ⟨r.res, max fr r.peak, 1 + r.steps⟩

def expressionI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    let r := unaryI n (fr + 1) d ts
    match r.res with
    | .ok (u, rest) =>
      let c := chainsI n (fr + 1) d [] [u] rest
      ⟨c.res, max fr (max r.peak c.peak), 1 + r.steps + c.steps⟩
    | .error k => ⟨.error k, max fr r.peak, 1 + r.steps⟩

def chainsI : Nat → Nat → Nat → List Expr → List Expr → List Tok → Run Expr
  | 0, _, _, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, dis, con, ts =>
    match ts with
    | .punct .amp true :: .punct .amp _ :: rest =>
      let r := unaryI n (fr + 1) d rest
      match r.res with
      | .ok (u, rest') =>
        let c := chainsI n fr d dis (con ++ [u]) rest'
        ⟨c.res, max fr (max r.peak c.peak), 1 + r.steps + c.steps⟩
      | .error k => ⟨.error k, max fr r.peak, 1 + r.steps⟩
    | .punct .pipe true :: .punct .pipe _ :: rest =>
      let r := unaryI n (fr + 1) d rest
      match r.res with
      | .ok (u, rest') =>
        let c := chainsI n fr d (dis ++ [chain .and con]) [u] rest'
        ⟨c.res, max fr (max r.peak c.peak), 1 + r.steps + c.steps⟩
      | .error k => ⟨.error k, max fr r.peak, 1 + r.steps⟩
    | _ => ⟨.ok (chain .or (dis ++ [chain .and con]), ts), fr, 1⟩

def unaryI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    let r := atomI n (fr + 1) d (bangs ts).2
    ⟨match r.res with
      | .ok (a, rest) => .ok (if (bangs ts).1 = 0 then a else .not (bangs ts).1 a, rest)
      | .error k => .error k,
     max fr r.peak, 1 + (bangs ts).1 + r.steps⟩

def atomI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    match ts with
    | .ident w :: rest =>
      if w = wIf then
        let r := conditionalI n (fr + 1) d ts
        ⟨r.res, max fr r.peak, 1 + r.steps⟩
      else if w = wTrue then ⟨.ok (.lit true, rest), fr, 1⟩
      else if w = wFalse then ⟨.ok (.lit false, rest), fr, 1⟩
      else if w.reserved then ⟨.error .unsupported, fr, 1⟩
      else ⟨.ok (.name w, rest), fr, 1⟩
    | .group δ g :: rest =>
      match δ with
      | .paren | .none =>
        match nested M d (.group δ g) with
        | .error k => ⟨.error k, fr, 1⟩
        | .ok d' =>
          let r := expressionI n (fr + 1) d' g
          ⟨match r.res with
            | .ok (e, []) => .ok (.group e, rest)
            | .ok (_, _ :: _) => .error .unsupported
            | .error k => .error k,
           max fr r.peak, 1 + r.steps⟩
      | .brace =>
        match nested M d (.group .brace g) with
        | .error k => ⟨.error k, fr, 1⟩
        | .ok d' =>
          let r := blockI n (fr + 1) d' ts
          ⟨match r.res with
            | .ok (e, rest') => .ok (.block e, rest')
            | .error k => .error k,
           max fr r.peak, 1 + r.steps⟩
      | .bracket => ⟨.error .unsupported, fr, 1⟩
    | _ => ⟨.error .unsupported, fr, 1⟩

def conditionalI : Nat → Nat → Nat → List Tok → Run Expr
  | 0, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, ts =>
    match nested M d (ts.headD (.ident wIf)) with
    | .error k => ⟨.error k, fr, 1⟩
    | .ok d' =>
      let r := clausesI n fr d' [] ts
      ⟨r.res, max fr r.peak, 1 + r.steps⟩

def clausesI : Nat → Nat → Nat → List (Expr × Expr) → List Tok → Run Expr
  | 0, _, _, _, _ => ⟨.error .fuel, 0, 0⟩
  | n + 1, fr, d, acc, ts =>
    let r := expressionI n (fr + 1) d ts.tail
    match r.res with
    | .error k => ⟨.error k, max fr r.peak, 1 + r.steps⟩
    | .ok (c, r1) =>
      let b := blockI n (fr + 1) d r1
      match b.res with
      | .error k => ⟨.error k, max fr (max r.peak b.peak), 1 + r.steps + b.steps⟩
      | .ok (bt, r2) =>
        match r2 with
        | .ident w :: r3 =>
          if w = wElse then
            if isWord wIf r3 then
              let c' := clausesI n fr d (acc ++ [(c, bt)]) r3
              ⟨c'.res, max fr (max (max r.peak b.peak) c'.peak),
               1 + r.steps + b.steps + c'.steps⟩
            else
              let o := blockI n (fr + 1) d r3
              ⟨match o.res with
                | .ok (ot, r4) => .ok (.ite (acc ++ [(c, bt)]) ot, r4)
                | .error k => .error k,
               max fr (max (max r.peak b.peak) o.peak), 1 + r.steps + b.steps + o.steps⟩
          else ⟨.error .unsupported, max fr (max r.peak b.peak), 1 + r.steps + b.steps⟩
        | _ => ⟨.error .unsupported, max fr (max r.peak b.peak), 1 + r.steps + b.steps⟩
end

/-- The instrumented body: the root `block` is frame 1. -/
def bodyI (n : Nat) (ts : List Tok) : Run Expr :=
  let r := blockI L M n 1 0 ts
  ⟨match r.res with
    | .ok (e, []) => .ok (e, [])
    | .ok (_, _ :: _) => .error .unsupported
    | .error k => .error k, r.peak, r.steps⟩

end Instrumented

end VavFragment

import Lean
import HeaderReaders

/-!
# Header readers: the models beside the production readers

A second file, not a root of the lab's library: `HeaderReaders.lean` does not import it and
no theorem depends on it. It imports the models (`HeaderReaders`) and the toolchain's `Lean`,
runs the models of Lake's reader (`kRead`) and the elaborator's reader (`pRead`) beside the
production `ParseImports.main` and `Parser.parseHeader` on a corpus it generates, and prints
per-family counts. What it can report is agreement on the inputs it ran, nothing more.

Arguments: none for the default run (every family, the large ones thinned by a stride),
`full` for every case, `dump FAMILY` to print one family's inputs as JSON strings; anything
else prints the usage to standard error and exits 2, as does a dump that prints nothing.
A run exits 1 if any comparison differed or ran out of fuel, if an adapter or model case
missed its expected class, if a family's `outside` count differs from `expectedOutside`, or
if the token tables differ; 0 otherwise. The README gives the build and
run commands.
-/
open Lean

namespace HeaderReaders.Compare

/-! ## The production readers, projected as the models report -/

/-- Name components, all strings; `none` on a numeric component. -/
def nameParts : Name → Option (List (List Char))
  | .anonymous => some []
  | .str p s => (nameParts p).map (· ++ [s.toList])
  | .num .. => none

/-- A nonempty name with string components only. -/
def nameOf (n : Name) : Option (List (List Char)) :=
  match nameParts n with
  | some (c :: cs) => some (c :: cs)
  | _ => none

def impOf (i : Import) : Option HeaderReaders.Imp :=
  (nameOf i.module).map fun ps => ⟨ps, i.isMeta, i.importAll, i.isExported⟩

/-- Lake's reader: `ParseImports.main` after `ParseImports.whitespace`, refused on an error;
the prelude bit from `keywordCore` probes; the two implicit `Init` records dropped; an empty
or numeric name is `outside` (reported as unusable). -/
def realK (text : String) : Out :=
  let s₀ := ParseImports.whitespace text {}
  let s := ParseImports.main text s₀
  if s.error?.isSome then .refuse else
  let sm := ParseImports.keywordCore "module" (ParseImports.setIsModule false)
    (ParseImports.setIsModule true) text s₀
  let marker := ParseImports.keywordCore "prelude"
    (fun _ st => { st with isModule := false }) (fun _ st => { st with isModule := true }) text sm
  let prelude := marker.isModule
  let imps := if prelude then s.imports.toList else s.imports.toList.drop 2
  match imps.mapM impOf with
  | some is => .accept ⟨s.isModule, prelude, is⟩
  | none => .outside

/-- An optional keyword node: `node null []` is absent, `node null [node kind [atom kw]]`
present; any other shape (an antiquotation or a splice, among others) is `none`. -/
def optKeyword (kind : SyntaxNodeKind) (kw : String) : Syntax → Option Bool
  | .node _ k #[] => if k == nullKind then some false else none
  | .node _ k #[.node _ k' #[.atom _ v]] =>
    if k == nullKind && k' == kind && v == kw then some true else none
  | _ => none

/-- One `Module.import` node of the plain shape: `public`?, `meta`?, the `import` atom,
`all`?, an identifier node with a nonempty name of string components, and an empty partial
trailing dot. Any other shape is `none`. -/
def plainImport (isModule : Bool) : Syntax → Option HeaderReaders.Imp
  | .node _ k #[pub, mt, .atom _ imp, al, .ident _ _ n _, .node _ dk #[]] => do
    guard (k == ``Parser.Module.import && imp == "import" && dk == nullKind)
    let pub ← optKeyword ``Parser.Module.«public» "public" pub
    let mt ← optKeyword ``Parser.Module.«meta» "meta" mt
    let al ← optKeyword ``Parser.Module.«all» "all" al
    let ps ← nameOf n
    return ⟨ps, mt, al, pub || !isModule⟩
  | _ => none

/-- A `Module.header` node of the plain shape: `module`?, `prelude`?, a list of plain imports.
Any other shape is `none`. -/
def plainHeader : Syntax → Option Proj
  | .node _ k #[md, pr, .node _ ik imps] => do
    guard (k == ``Parser.Module.header && ik == nullKind)
    let isModule ← optKeyword ``Parser.Module.moduleTk "module" md
    let prelude ← optKeyword ``Parser.Module.«prelude» "prelude" pr
    let is ← imps.toList.mapM (plainImport isModule)
    return ⟨isModule, prelude, is⟩
  | _ => none

/-- The elaborator's reader: `Parser.parseHeader`, refused on any error message; module,
prelude and import records read from the plain syntax shape, checking the kind of every node
and the value of every atom it reads; any other shape is `outside` (reported as unusable). -/
def realP (text : String) : IO Out := do
  let (h, _, msgs) ← Parser.parseHeader (Parser.mkInputContext text "<input>")
  if msgs.hasErrors then return .refuse
  return match plainHeader h.raw with
    | some proj => .accept proj
    | none => .outside

/-- The header parser's token table as the toolchain builds it, sorted. -/
def realTokenTable : IO (List String) := do
  let env ← mkEmptyEnvironment
  let tokens := (Parser.Module.updateTokens (Parser.getTokenTable env)).values
  return (tokens.qsort (· < ·)).toList

/-! ## The corpus -/

/-- Fifty openers, a space, fifty closers, ` import A`. -/
def nest50 : String :=
  String.join (List.replicate 50 "/-") ++ " " ++ String.join (List.replicate 50 "-/") ++ " import A"

/-- The intake's 142 hand probes. -/
def probes : List String := [
  "/- /- -/ -/ import A", "/- /- -/ import A",
  nest50,
  "/- x", "import A /- x", "import /- x", "/-/- -/ import A", "/-x--/ import A",
  "import /-x--/ A", "/-x--/x-/ import A", "import A\n/-x--/x-/\nimport B", "import/-x--/A",
  "/-- d -/\nimport A", "/-! d -/\nimport A", "import A\n/-! d -/\nimport B",
  "import A/--\t", "import A/-- d -/", "prelude\nimport A", "prelude import A", "preludeX\n",
  "preludeX\nimport A", "module\nimport A", "module", "module prelude import A",
  "prelude module import A", "module\npublic import A", "public import A",
  "module\nmeta import A", "module\nimport all A", "module\npublic meta import A",
  "module\nmeta public import A", "module\npublic import all A", "private import A",
  "module\nprivate import A", "module\npublicimport A", "module\nmetaimport A",
  "module\nimport allA", "module\nimport alloy", "import alloy", "module\nimport all.B",
  "import «A.B»", "import «A».B", "import A.«B.C»", "import «»", "import «A", "import «A»B",
  "import A.1", "import A.1B", "import 1A", "import A1.B2", "import A.", "import A..B",
  "import α", "import λ", "import Α", "import Π", "import ℕ", "import 𝔸", "import é",
  "import A×", "import A₁", "import A₊", "import A₊\n", "import A₍", "import A₏",
  "import Aₐ", "import Aᵢ", "import Aⱼ", "import A'", "import A!", "import A?", "import Ā",
  "import ſ", "import ƀ", "x₊\t", "import A.B₊ C", "import A\r\nimport B",
  "import A\rimport B", "import\r\nA", "\r\nimport A", "import A\r", "/- a\r\n-/ import A",
  "/- a\r-/ import A", "\ufeffimport A", "import A\ufeff", "import \ufeffA", "\timport A",
  "import\tA", "import A\t", "import A\n\t", "/-\t-/ import A", "-- \t\nimport A",
  "import A\x00", "\x00import A", "import \x00A", "/- \x00 -/ import A", "impor", "import",
  "import ", "module\nimport all", "/", "-", "/-", "\"abc", "'a", "r#\"x", "0x", "1e", "«ab",
  "import A\n\"abc", "import def", "import all", "import module", "import import",
  "import at", "import Type", "import Type.A", "import def.A", "import A.def",
  "import let_λ", "import binop%", "import A/-x-/", "import A--x", "import/-x-/A",
  "import--x\nA", "module/-x-/import A", "prelude--x\nimport A", "import A/--x-/",
  "import A/-!x-/", "def/-x-/", "import A-", "import A-/", "import\u00a0A", "import A\u2028",
  "import A import B", "import A.B.C", "import A\n\nimport B", "-- c", "import A -- c",
  "importFoo", "import allocator", "import A,"
]

/-- Expected class of the elaborator adapter on one input. -/
inductive Expect where
  | unusable
  | refused
  | accepted (h : Proj)

/-- `unusable` is met by `outside` (the adapter's unusable syntax, or the model's `outside`). -/
def Expect.holds : Expect → Out → Bool
  | .unusable, .outside => true
  | .refused, .refuse => true
  | .accepted h, .accept h' => h == h'
  | _, _ => false

/-- Adapter regression cases: an antiquotation or splice at each position the elaborator
adapter projects, which `parseHeader` accepts without an error message, each expected
unusable; and a token antiquotation after `module`, which the header parser does not take
(no `%` token), expected accepted as a plain header. -/
def adapterCases : List (String × Expect) :=
  [("$h:header\nimport A", .unusable),
   ("$x\nimport A", .unusable),
   ("$[module]?\nimport A", .unusable),
   ("module\n$x:prelude\nimport A", .unusable),
   ("module\n$[prelude]?\nimport A", .unusable),
   ("import A\n$x\nimport C", .unusable),
   ("import A\n$[import B]*\nimport C", .unusable),
   ("module\n$x:public import A", .unusable),
   ("module\n$[public]? import A", .unusable),
   ("module\npublic $x:meta import A", .unusable),
   ("module\npublic $[meta]? import A", .unusable),
   ("module\nimport $x:all A", .unusable),
   ("module\nimport $[all]? A", .unusable),
   ("import $x", .unusable),
   ("import A.$x", .unusable),
   ("module%$x\nimport A", .accepted ⟨true, false, []⟩)]

/-- Elaborator-model regression cases, each with the expected class of `pRead`: trivia
after the partial trailing dot (a space, a line comment, a block comment, a newline), each
with nothing, an identifier, or `$x` after it, refused; `$x` directly after the dot,
`outside`; `$x` directly after the identifier, `outside` at the next directive; a literal
at the start of a directive after an import, ending the header there; a literal where `all`
or the identifier must stand, refused; and a `$` at each site where the model lexes it as
an atom: followed by a tab or an unterminated block comment (a trivia error after the `$`),
by a space, or by a character no antiquotation takes, at the `module` and `prelude`
positions, in the atomic prefix, at `all`, at the identifier, after the identifier and
after the dot. Refusals and acceptances are also compared with the production reader. -/
def modelCases : List (String × Expect) :=
  [("import A. ", .refused), ("import A. B", .refused), ("import A. $x", .refused),
   ("import A.--c", .refused), ("import A.--c\nB", .refused), ("import A.--c\n$x", .refused),
   ("import A./-c-/", .refused), ("import A./-c-/B", .refused),
   ("import A./-comment-/$x", .refused),
   ("import A.\n", .refused), ("import A.\nB", .refused), ("import A.\n$x", .refused),
   ("import A.$x", .unusable), ("import A$x", .unusable),
   ("import A\n\"x\"", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("import A\n1", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("import \"x\"", .refused), ("module\nimport all \"x\"", .refused),
   ("module\nimport all 1", .refused),
   ("$\t", .refused), ("$/- x", .refused), ("$ x", .accepted ⟨false, false, []⟩),
   ("$%", .accepted ⟨false, false, []⟩), ("module\n$\t", .refused),
   ("import A\n$\t", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("import A\n$ x", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("module\npublic $\t", .accepted ⟨true, false, []⟩),
   ("module\nimport all $\t", .refused),
   ("import $\t", .refused), ("import $ x", .refused), ("import $%", .refused),
   ("import A$\t", .refused), ("import A$/- x", .refused),
   ("import A$ x", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("import A$", .accepted ⟨false, false, [⟨["A".toList], false, false, true⟩]⟩),
   ("import A.$\t", .refused), ("import A.$ x", .refused), ("import A.$%", .refused)]

/-- Words of length `n` over `alphabet`, the first position varying slowest. -/
def wordsOf (alphabet : List String) : Nat → List String
  | 0 => [""]
  | n + 1 => alphabet.flatMap fun c => (wordsOf alphabet n).map (c ++ ·)

/-- The bundle's bounded families (comments, raw strings, lookahead, names, anchors),
regenerated here from the rules of its `_cases.py`: 7,488 inputs. -/
def bundle : List String :=
  let comments := (List.range 7).flatMap fun n => (wordsOf ["/", "-", "x"] n).flatMap fun w =>
    [("/-", "-/ import Amber\n"), ("import /-", "-/ Amber\n"),
      ("import Amber /-", "-/\nimport Blue\n"), ("def /-", "-/\nimport Blue\n"),
      ("prelude\ndef /-", "-/\nimport Blue\n")].map fun (l, r) => l ++ w ++ r
  let hashes (k : Nat) := String.join (List.replicate k "#")
  let raw := [0, 1, 2, 3, 8, 31, 64].flatMap fun n =>
    let lens := (if n = 0 then [0, 1] else [n - 1, n, n + 1])
    (lens.flatMap fun j => lens.map fun k => (j, k)).flatMap fun (j, k) =>
      let tok := "r" ++ hashes n ++ "\"x\"" ++ hashes j ++ "c\"" ++ hashes k
      ["", "import Amber\n"].flatMap fun start => ["", "\t"].map fun stop => start ++ tok ++ stop
  let lookahead :=
    ["", "module\n", "prelude\n", "import Amber\n", "module\nimport Amber\n"].flatMap fun p =>
    ["def", "Alpha", "importFoo", "/--", "/-!", "\"", "'", "\"\\x0g\"", "\"a\\\n  b\"", "`",
      "0x", "1e+", "$", "«part»"].flatMap fun t =>
    ["", " ", "\n", "\r\n", "\r", "\t", "/-x", "/-/-", "/-x-/"].flatMap fun sep =>
    ["", "\nimport Blue\n"].map fun suf => p ++ t ++ sep ++ suf
  let names := ["", "module\n"].flatMap fun h =>
    ["import ", "public import ", "meta import ", "public meta import ", "import all ",
      "public import all ", "meta import all ", "public meta import all "].flatMap fun m =>
    ["Amber.Blue", "Amber.Amber", "amber", "module", "module.Blue", "Amber.module",
      "Amber.«blue»", "Γ.α", "importFoo", "Amber.", "Amber..Blue"].flatMap fun nm =>
    ["\n", "/--\t", "\nimport Blue\nimport Blue\n"].map fun tl => h ++ m ++ nm ++ tl
  let anchors := ["/-/-x-/ import Amber\n\" -/ \"q\"\n", "import Amber\n\nimport Blue\n",
    "import Aa\nimport Ab\nimport Aa\n"]
  comments ++ raw ++ lookahead ++ names ++ anchors

/-- `HeaderReaders.fam n m l` for `1 ≤ n ≤ 16`, `0 ≤ m, l ≤ 16`: 4,624 inputs. -/
def rawFamily : List String :=
  (List.range 16).flatMap fun i => (List.range 17).flatMap fun m => (List.range 17).map fun l =>
    String.ofList (HeaderReaders.fam (i + 1) m l)

/-- Pair alphabet: the 128 ASCII characters and nine others. -/
def pairAlphabet : List String :=
  (List.range 128).map (fun n => (Char.ofNat n).toString) ++
    ["λ", "«", "»", "\u208a", "·", "←", "α", "₁", "é"]

/-- Triple alphabet: forty characters. -/
def tripleAlphabet : List String :=
  ["#", "$", "%", "'", "\"", "`", ".", "(", ")", "[", "]", "{", "}", "_", "-", "/", "!", "?",
    ":", ";", "=", "<", ">", "|", "@", "&", "*", "+", ",", "r", "x", "0", "e", "1", "\\", " ",
    "\n", "λ", "«", "»"]

/-- The four first-token frames: with and without a leading `module` line, before a tab and
at the end of the input. -/
def frames (w : String) : List String :=
  ["", "module\n"].flatMap fun p => ["\t", ""].map fun s => p ++ w ++ s

/-! ## Running -/

structure Tally where
  cases : Nat := 0
  kEq : Nat := 0
  kNe : Nat := 0
  kFuel : Nat := 0
  pOut : Nat := 0
  pEq : Nat := 0
  pNe : Nat := 0
  pUnusable : Nat := 0
  pFuel : Nat := 0

def Tally.add (a b : Tally) : Tally :=
  ⟨a.cases + b.cases, a.kEq + b.kEq, a.kNe + b.kNe, a.kFuel + b.kFuel, a.pOut + b.pOut,
    a.pEq + b.pEq, a.pNe + b.pNe, a.pUnusable + b.pUnusable, a.pFuel + b.pFuel⟩

/-- Run both models and both production readers on one input. -/
def runOne (t : Tally) (text : String) (shown : IO.Ref Nat) : IO Tally := do
  let mut t := { t with cases := t.cases + 1 }
  let mk := kRead text.toList
  let rk := realK text
  if mk == .noFuel then t := { t with kFuel := t.kFuel + 1 }
  if mk == rk then t := { t with kEq := t.kEq + 1 } else
    t := { t with kNe := t.kNe + 1 }
    if (← shown.get) < 20 then
      shown.modify (· + 1)
      IO.println s!"  Lake mismatch {repr text}: model {repr mk}, reader {repr rk}"
  let mp := pRead text.toList
  if mp == .noFuel then return { t with pFuel := t.pFuel + 1 }
  if mp == .outside then return { t with pOut := t.pOut + 1 }
  let rp ← realP text
  if rp == .outside then t := { t with pUnusable := t.pUnusable + 1 }
  if mp == rp then return { t with pEq := t.pEq + 1 }
  if (← shown.get) < 20 then
    shown.modify (· + 1)
    IO.println s!"  elaborator mismatch {repr text}: model {repr mp}, reader {repr rp}"
  return { t with pNe := t.pNe + 1 }

def Tally.line (name : String) (t : Tally) : String :=
  s!"{name}: {t.cases} cases; Lake model {t.kEq} equal, {t.kNe} differ, {t.kFuel} noFuel; " ++
  s!"elaborator model {t.pOut} outside, {t.pEq} equal, {t.pNe} differ " ++
  s!"({t.pUnusable} unusable), {t.pFuel} noFuel"

/-- The families, with the stride for words and scalars (1 in the full run). -/
def families (wordStride scalarStride : Nat) :
    List (String × ((String → IO Unit) → IO Unit)) :=
  let list (xs : List String) := fun (f : String → IO Unit) => xs.forM f
  let words (alphabet : List String) (n : Nat) := fun (f : String → IO Unit) => do
    let ws := wordsOf alphabet n
    for (w, i) in ws.zipIdx do
      if i % wordStride == 0 then
        for x in frames w do f x
  let scalars (wrap : String → String) := fun (f : String → IO Unit) => do
    for n in [0:0x110000] do
      if n % scalarStride == 0 && n.isValidChar then f (wrap (Char.ofNat n).toString)
  [("probes", list probes), ("adapter", list (adapterCases.map (·.1))),
    ("model", list (modelCases.map (·.1))),
    ("bundle", list bundle), ("raw", list rawFamily),
    ("pairs", words pairAlphabet 2), ("triples", words tripleAlphabet 3),
    ("scalar-continuation", scalars fun c => "import A" ++ c ++ "\n"),
    ("scalar-name-start", scalars fun c => "import " ++ c ++ "\n"),
    ("scalar-first-token", scalars fun c => c ++ "\t")]

/-- One outcome on one line: name components as strings, then the flags that are set. -/
def render : Out → String
  | .refuse => "refused"
  | .outside => "unusable syntax"
  | .noFuel => "no fuel"
  | .accept h =>
    let imp (i : HeaderReaders.Imp) : String :=
      (Json.arr (i.parts.toArray.map fun p => Json.str (String.ofList p))).compress ++
        (if i.isMeta then " meta" else "") ++ (if i.importAll then " all" else "") ++
        (if i.isExported then " exported" else "")
    s!"module {h.isModule}, prelude {h.prelude}, imports [{", ".intercalate (h.imports.map imp)}]"

/-- Inputs printed one per line with both production readers' projected outcomes. -/
def observed : List String :=
  ["import /-x--/ A", "module\nimport alloy", "/-x--/x-/ import A", "importFoo",
    "module\nimport allA", "module\npublicimport A", "import\tA", "import /- x",
    "import A\nimport\tB", "import A.", "import A.1", "import def", "preludeX",
    "import A\u208a", "r#\"\"x\"#\t", "r#\"\"#x\"#\t"]

/-- The elaborator model's expected `outside` count per family: (default run, full run). A
change to the model that moves inputs into or out of its fragment must update this table; a
run whose count differs exits 1 and names the family. -/
def expectedOutside : List (String × Nat × Nat) :=
  [("probes", (4, 4)), ("adapter", (15, 15)), ("model", (2, 2)),
   ("bundle", (218, 218)), ("raw", (0, 0)), ("pairs", (894, 7132)),
   ("triples", (3616, 28968)), ("scalar-continuation", (0, 1)),
   ("scalar-name-start", (0, 0)), ("scalar-first-token", (0, 12))]

end HeaderReaders.Compare

def usage : String :=
  "usage: lean --run Compare.lean [full | dump FAMILY]\n" ++
  "  no argument: the default run; full: every case; dump FAMILY: print one family's inputs\n" ++
  "  families: " ++ ", ".intercalate ((HeaderReaders.Compare.families 1 1).map (·.1))

open HeaderReaders HeaderReaders.Compare in
/-- Exit 0 when every comparison agreed and every adapter case met its expectation; 1
otherwise; 2 on a usage error or an empty dump. -/
def main (args : List String) : IO UInt32 := do
  let names := (families 1 1).map (·.1)
  match args with
  | ["dump", fam] =>
    if !names.contains fam then
      IO.eprintln s!"unknown family {fam}\n{usage}"
      return 2
    let count ← IO.mkRef 0
    for (name, run) in families 1 1 do
      if name == fam then
        run fun x => do
          IO.println (Json.str x).compress
          count.modify (· + 1)
    if (← count.get) == 0 then
      IO.eprintln s!"family {fam} produced no input"
      return 2
    return 0
  | [] | ["full"] => pure ()
  | _ =>
    IO.eprintln usage
    return 2
  let (wordStride, scalarStride, label) :=
    if args == ["full"] then (1, 1, "full") else (8, 128, "default")
  let real ← realTokenTable
  let mine := (HeaderReaders.tokenTable.toArray.qsort (· < ·)).toList
  IO.println s!"token table: toolchain {real.length} entries, model {mine.length}, same list: {real == mine}"
  for x in observed do
    IO.println s!"observed {(Json.str x).compress}: Lake reader {render (realK x)}; elaborator reader {render (← realP x)}"
  let mut adapterFail := 0
  for (x, e) in adapterCases do
    let r ← realP x
    if !e.holds r then
      adapterFail := adapterFail + 1
      IO.println s!"  adapter case {(Json.str x).compress}: expected class not met, got {render r}"
  IO.println s!"adapter cases: {adapterCases.length}, expected class met: {adapterCases.length - adapterFail}, not met: {adapterFail}"
  let mut modelFail := 0
  for (x, e) in modelCases do
    let r := pRead x.toList
    if !e.holds r then
      modelFail := modelFail + 1
      IO.println s!"  model case {(Json.str x).compress}: expected class not met, got {render r}"
  IO.println s!"model cases: {modelCases.length}, expected class met: {modelCases.length - modelFail}, not met: {modelFail}"
  IO.println s!"run: {label} (word stride {wordStride}, scalar stride {scalarStride})"
  let shown ← IO.mkRef 0
  let mut total : Tally := {}
  let mut outsideFail := 0
  for (name, run) in families wordStride scalarStride do
    let acc ← IO.mkRef ({} : Tally)
    run fun x => do acc.set (← runOne (← acc.get) x shown)
    let t ← acc.get
    IO.println (Tally.line name t)
    total := total.add t
    let want := (expectedOutside.lookup name).map fun (d, fl) => if label == "full" then fl else d
    if want != some t.pOut then
      outsideFail := outsideFail + 1
      IO.println s!"  family {name}: outside count {t.pOut}, expected {want.map toString |>.getD "none"}"
  IO.println (Tally.line "total" total)
  IO.println s!"outside counts: {outsideFail} families differ from the expected table"
  let bad := adapterFail + modelFail + outsideFail + total.kNe + total.kFuel + total.pNe +
    total.pFuel + (if real == mine then 0 else 1)
  return if bad == 0 then 0 else 1

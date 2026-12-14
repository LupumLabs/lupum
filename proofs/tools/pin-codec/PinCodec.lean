/-!
# Pin codec lab

Asks whether a pin file is an authority only if its codec is canonical. What is proved:
authentication needs only a hash that does not collide on the strings compared
(`authentication`); bytes are `Settled` (every sound and complete decoder reads them
alike, and the reading re-encodes to them) exactly when `decode` accepts them
(`settled_iff_decode_accepts`).

Modelled format: the pin of the merci gate slice (branch `claude/merci-lean`), whose
identity row reads `# merci compiled surface ... commit <40 hex>`, then
`path TAB digest LF` rows, no footer. Not dev's checked-in `marcellus.pin`, whose format
differs (`dev_pin_refused`), and not the fixture format.

Bytes are `List UInt8`, so statements range over every byte string.
-/

namespace PinCodec

abbrev Bytes := List UInt8
/-- `(path, digest)`. -/
abbrev Row := Bytes × Bytes

/-- ASCII text as bytes. Constants and witnesses only; non-ASCII would truncate. -/
def ascii (s : String) : Bytes := s.toList.map Char.toUInt8

def LF : UInt8 := 10
def TAB : UInt8 := 9
def CR : UInt8 := 13
def SLASH : UInt8 := 47
def DOT : UInt8 := 46

/-- The first line of the slice pin (`slicePin`) up to its 40 hex digits. Irreducible
to keep elaboration from unfolding the literal. -/
@[irreducible] def ident : Bytes := ascii "# merci compiled surface (Cargo.toml and src/), identified by the repository commit; imported from https://github.com/LupumLabs/marcellus commit "

/-! ## Records and well-formedness -/

/-- Lowercase hex digit. -/
def isHex (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)

def hexN (n : Nat) (s : Bytes) : Bool := s.length == n && s.all isHex

/-- Letters, digits, `.`, `_`, `-`, `/`. -/
def isPathByte (c : UInt8) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
  c == 45 || c == 46 || c == 47 || c == 95

/-- Split on `/`. -/
def segments : Bytes → List Bytes
  | [] => [[]]
  | c :: cs =>
    match segments cs with
    | [] => []
    | s :: ss => if c = SLASH then [] :: s :: ss else (c :: s) :: ss

/-- No `..` anywhere (the slice script's `*..*` pattern). -/
def noDotDot : Bytes → Bool
  | a :: b :: r => !(a == DOT && b == DOT) && noDotDot (b :: r)
  | _ => true

/-- Alphabet, no `..`, every segment non-empty and not `.`. -/
def pathOK (p : Bytes) : Bool :=
  p.all isPathByte && noDotDot p && (segments p).all fun s => !s.isEmpty && s != [DOT]

def rowOK (r : Row) : Bool := pathOK r.1 && hexN 64 r.2

/-- Lexicographic order on bytes. -/
def lt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lt as bs)

/-- Strictly increasing paths. -/
def sorted : List Row → Bool
  | a :: b :: r => lt a.1 b.1 && sorted (b :: r)
  | _ => true

structure Record where
  origin : Bytes
  rows : List Row
deriving DecidableEq

/-- Origin 40 lowercase hex digits, rows non-empty, rows well formed, paths strictly
increasing. -/
def wf (r : Record) : Bool :=
  hexN 40 r.origin && !r.rows.isEmpty && r.rows.all rowOK && sorted r.rows

def WellFormed (r : Record) : Prop := wf r = true

instance : DecidablePred WellFormed := fun r => inferInstanceAs (Decidable (wf r = true))

/-! ## Codec -/

def unlines : List Bytes → Bytes
  | [] => []
  | l :: ls => l ++ LF :: unlines ls

def rowLine (r : Row) : Bytes := r.1 ++ TAB :: r.2

def encode (r : Record) : Bytes := unlines ((ident ++ r.origin) :: r.rows.map rowLine)

/-- LF-terminated lines, and the unterminated tail. -/
def lines : Bytes → List Bytes × Bytes
  | [] => ([], [])
  | c :: cs =>
    let r := lines cs
    if c = LF then ([] :: r.1, r.2)
    else match r.1 with
      | [] => ([], c :: r.2)
      | l :: ls => ((c :: l) :: ls, r.2)

/-- Split at the first TAB. -/
def breakTab : Bytes → Option Row
  | [] => none
  | c :: cs => if c = TAB then some ([], cs) else (breakTab cs).map fun x => (c :: x.1, x.2)

def parseRows : List Bytes → Option (List Row)
  | [] => some []
  | l :: ls =>
    match breakTab l, parseRows ls with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def stripPrefix : Bytes → Bytes → Option Bytes
  | [], s => some s
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then stripPrefix as bs else none

/-- Identity row, then rows. No checks. -/
def parse : List Bytes → Option Record
  | [] => none
  | h :: body =>
    match stripPrefix ident h, parseRows body with
    | some o, some rs => some ⟨o, rs⟩
    | _, _ => none

def check (ok : Record → Bool) (r : Record) : Option Record := if ok r then some r else none

/-- Final LF required, then parse, then `ok`. -/
def decodeBy (ok : Record → Bool) (b : Bytes) : Option Record :=
  if (lines b).2 = [] then (parse (lines b).1).bind (check ok) else none

def decode : Bytes → Option Record := decodeBy wf

/-! ## Specification predicates -/

/-- H0 as a specification: outputs are well formed. -/
def SoundOnly (d : Bytes → Option Record) : Prop := ∀ b r, d b = some r → WellFormed r

def Canonical (d : Bytes → Option Record) : Prop := ∀ b r, d b = some r → encode r = b

/-- Two distinct byte strings, one record. -/
def Collides (d : Bytes → Option Record) : Prop :=
  ∃ b₁ b₂ r, b₁ ≠ b₂ ∧ d b₁ = some r ∧ d b₂ = some r

theorem not_canonical_of_collides {d : Bytes → Option Record} (h : Collides d) :
    ¬ Canonical d := by
  intro hc
  obtain ⟨b₁, b₂, r, hne, h₁, h₂⟩ := h
  exact hne ((hc b₁ r h₁).symm.trans (hc b₂ r h₂))

theorem bind_check {ok : Record → Bool} {o : Option Record} {r : Record}
    (h : o.bind (check ok) = some r) : o = some r ∧ ok r = true := by
  cases o with
  | none => simp at h
  | some r' =>
    simp only [Option.bind, check] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · simp at h

theorem bind_check_sound {o : Option Record} {r : Record}
    (h : o.bind (check wf) = some r) : WellFormed r := (bind_check h).2

/-! ## H1: canonicity -/

theorem lines_spec (b : Bytes) : unlines (lines b).1 ++ (lines b).2 = b := by
  induction b with
  | nil => rfl
  | cons c cs ih =>
    simp only [lines]
    split
    · rename_i hc; subst hc; simp [unlines, ih]
    · cases h : (lines cs).1 with
      | nil => rw [h] at ih; simp [unlines] at ih ⊢; exact ih
      | cons l ls =>
        rw [h] at ih
        simp only [unlines, List.cons_append, List.append_assoc] at ih ⊢
        rw [ih]

theorem breakTab_spec : ∀ {l : Bytes} {x : Row}, breakTab l = some x → l = rowLine x
  | [], _, h => by simp [breakTab] at h
  | c :: cs, x, h => by
    simp only [breakTab] at h
    split at h
    · rename_i hc; cases h; subst hc; rfl
    · cases h' : breakTab cs with
      | none => rw [h'] at h; simp at h
      | some y =>
        rw [h'] at h; simp at h; subst h
        simp [rowLine, breakTab_spec h']

theorem parseRows_spec : ∀ {ls : List Bytes} {rs : List Row},
    parseRows ls = some rs → ls = rs.map rowLine
  | [], rs, h => by simp [parseRows] at h; subst h; rfl
  | l :: ls, rs, h => by
    simp only [parseRows] at h
    split at h
    · rename_i x xs hx hxs; cases h
      simp [breakTab_spec hx, parseRows_spec hxs]
    · simp at h

theorem stripPrefix_spec : ∀ {a s o : Bytes}, stripPrefix a s = some o → s = a ++ o
  | [], s, o, h => by simp [stripPrefix] at h; simp [h]
  | _ :: _, [], _, h => by simp [stripPrefix] at h
  | a :: as, b :: bs, o, h => by
    simp only [stripPrefix] at h
    split at h
    · rename_i hab; subst hab; simp [stripPrefix_spec h]
    · simp at h

theorem parse_spec {ls : List Bytes} {r : Record} (h : parse ls = some r) :
    unlines ls = encode r := by
  cases ls with
  | nil => simp [parse] at h
  | cons hd body =>
    simp only [parse] at h
    split at h
    · rename_i o rs ho hrs; cases h
      simp [encode, stripPrefix_spec ho, parseRows_spec hrs]
    · simp at h

/-- Canonicity is a property of framing and parsing: any check on top keeps it. -/
theorem decodeBy_canonical (ok : Record → Bool) : Canonical (decodeBy ok) := by
  intro b r h
  simp only [decodeBy] at h
  split at h
  · rename_i ht
    have hb := lines_spec b
    rw [ht, List.append_nil] at hb
    rw [← parse_spec (bind_check h).1, hb]
  · simp at h

/-- H1. -/
theorem h1_canonical {b : Bytes} {r : Record} (h : decode b = some r) : encode r = b :=
  decodeBy_canonical wf b r h

/-! ## H2: completeness -/

theorem lines_line {l : Bytes} (hl : LF ∉ l) (rest : Bytes) :
    lines (l ++ LF :: rest) = (l :: (lines rest).1, (lines rest).2) := by
  induction l with
  | nil => simp [lines]
  | cons c l ih =>
    have hc : c ≠ LF := fun h => hl (h ▸ List.mem_cons_self)
    have hl' : LF ∉ l := fun h => hl (List.mem_cons_of_mem _ h)
    simp [lines, hc, ih hl']

theorem lines_unlines : ∀ {ls : List Bytes}, (∀ l ∈ ls, LF ∉ l) → lines (unlines ls) = (ls, [])
  | [], _ => rfl
  | l :: ls, h => by
    simp only [unlines]
    rw [lines_line (h l List.mem_cons_self), lines_unlines (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))]

theorem breakTab_rowLine {p : Bytes} (hp : TAB ∉ p) (d : Bytes) :
    breakTab (p ++ TAB :: d) = some (p, d) := by
  induction p with
  | nil => simp [breakTab]
  | cons c p ih =>
    have hc : c ≠ TAB := fun h => hp (h ▸ List.mem_cons_self)
    have hp' : TAB ∉ p := fun h => hp (List.mem_cons_of_mem _ h)
    simp [breakTab, hc, ih hp']

theorem parseRows_map : ∀ {rs : List Row}, (∀ x ∈ rs, TAB ∉ x.1) →
    parseRows (rs.map rowLine) = some rs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map, parseRows, rowLine]
    rw [breakTab_rowLine (h x List.mem_cons_self),
      parseRows_map (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem stripPrefix_append : ∀ (a o : Bytes), stripPrefix a (a ++ o) = some o
  | [], _ => rfl
  | a :: as, o => by simp [stripPrefix, stripPrefix_append as o]

theorem not_mem_of_all {f : UInt8 → Bool} {s : Bytes} {c : UInt8}
    (hs : s.all f = true) (hc : f c = false) : c ∉ s := by
  intro h
  have := List.all_eq_true.mp hs c h
  rw [hc] at this
  contradiction

theorem pathOK_all {p : Bytes} (h : pathOK p = true) : p.all isPathByte = true := by
  simp only [pathOK, Bool.and_eq_true] at h
  exact h.1.1

/-- The encoding of a well-formed record frames and parses back to it. -/
theorem encode_frames {r : Record} (h : WellFormed r) :
    lines (encode r) = ((ident ++ r.origin) :: r.rows.map rowLine, []) ∧
    parse ((ident ++ r.origin) :: r.rows.map rowLine) = some r := by
  have hw := h
  simp only [WellFormed, wf, hexN, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨_, ho⟩, _⟩, hrows⟩, _⟩ := hw
  have hrow : ∀ x ∈ r.rows, LF ∉ x.1 ∧ TAB ∉ x.1 ∧ LF ∉ x.2 := by
    intro x hx
    have hx' := List.all_eq_true.mp hrows x hx
    simp only [rowOK, hexN, Bool.and_eq_true] at hx'
    have hp := pathOK_all hx'.1
    exact ⟨not_mem_of_all hp (by decide), not_mem_of_all hp (by decide),
      not_mem_of_all hx'.2.2 (by decide)⟩
  have hident : LF ∉ ident := by decide +kernel
  have hlf : ∀ l ∈ (ident ++ r.origin) :: r.rows.map rowLine, LF ∉ l := by
    intro l hl
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with hl | ⟨x, hx, hl⟩
    · subst hl
      simp only [List.mem_append, not_or]
      exact ⟨hident, not_mem_of_all ho (by decide)⟩
    · subst hl
      obtain ⟨h1, _, h3⟩ := hrow x hx
      simp only [rowLine, List.mem_append, List.mem_cons, not_or]
      exact ⟨h1, by decide, h3⟩
  have hparse : parse ((ident ++ r.origin) :: r.rows.map rowLine) = some r := by
    simp only [parse]
    rw [stripPrefix_append, parseRows_map (fun x hx => (hrow x hx).2.1)]
  exact ⟨lines_unlines hlf, hparse⟩

/-- H2. -/
theorem h2_complete {r : Record} (h : WellFormed r) : decode (encode r) = some r := by
  obtain ⟨hl, hp⟩ := encode_frames h
  simp [decode, decodeBy, hl, hp, check, show wf r = true from h]

/-- `decode` also meets H0's property. -/
theorem decode_soundOnly : SoundOnly decode := by
  intro b r h
  simp only [decode, decodeBy] at h
  split at h
  · exact bind_check_sound h
  · simp at h

/-! ## H3: injectivity and binding -/

/-- H3. -/
theorem h3_injective {b₁ b₂ : Bytes} {r : Record}
    (h₁ : decode b₁ = some r) (h₂ : decode b₂ = some r) : b₁ = b₂ :=
  (h1_canonical h₁).symm.trans (h1_canonical h₂)

/-- H3: on decodable `b₁`, `b₂`, if `H` does not collide on these two strings (`hnc`),
equal hashes iff equal records. Only `→` uses `hnc`; `←` is H1 alone. -/
theorem h3_digest_binds {α : Sort _} (H : Bytes → α) {b₁ b₂ : Bytes} {r₁ r₂ : Record}
    (hnc : H b₁ = H b₂ → b₁ = b₂) (h₁ : decode b₁ = some r₁) (h₂ : decode b₂ = some r₂) :
    H b₁ = H b₂ ↔ r₁ = r₂ := by
  constructor
  · intro h
    have := hnc h
    subst this
    rw [h₁] at h₂
    exact Option.some.inj h₂
  · intro h
    subst h
    rw [h3_injective h₁ h₂]

/-- `encode` is injective on well-formed records (from H2). -/
theorem encode_injective {r₁ r₂ : Record} (h₁ : WellFormed r₁) (h₂ : WellFormed r₂)
    (h : encode r₁ = encode r₂) : r₁ = r₂ := by
  have e₁ := h2_complete h₁
  rw [h, h2_complete h₂] at e₁
  exact (Option.some.inj e₁).symm

/-! ## Witness material -/

def cargo : Bytes := ascii "Cargo.toml"
def lib : Bytes := ascii "src/lib.rs"
def evil : Bytes := ascii "src/evil.rs"
def z40 : Bytes := List.replicate 40 48
def da : Bytes := List.replicate 64 97
def db : Bytes := List.replicate 64 98
def r0 : Record := ⟨z40, [(cargo, da), (lib, db)]⟩
def b0 : Bytes := encode r0

theorem r0_wf : WellFormed r0 := by decide +kernel
theorem decode_b0 : decode b0 = some r0 := by decide +kernel

/-! ## H0: soundness of outputs is not a specification -/

/-- Lax framing: an unterminated last row is dropped. -/
def decodeLax (b : Bytes) : Option Record := (parse (lines b).1).bind (check wf)

theorem decodeLax_soundOnly : SoundOnly decodeLax := fun _ _ h => bind_check_sound h

/-- `b0` plus a row for `src/evil.rs` with no final LF. -/
def bLax : Bytes := b0 ++ evil ++ TAB :: da

theorem decodeLax_collides : Collides decodeLax :=
  ⟨b0, bLax, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- H0 refuted as a specification. -/
theorem h0_refuted : ¬ ∀ d : Bytes → Option Record, SoundOnly d → Canonical d :=
  fun h => not_canonical_of_collides decodeLax_collides (h _ decodeLax_soundOnly)

/-- The intake's phrasing: `decodeLax` returns `r0` and `encode r0` is not the input. -/
theorem h0_hidden_row : decodeLax bLax = some r0 ∧ encode r0 ≠ bLax := by decide +kernel

/-! ## H4: relaxed decoders collide (order and multiplicity: see the finding below) -/

theorem sound_of_if {c : Prop} [Decidable c] {o : Option Record} {r : Record}
    (h : (if c then o.bind (check wf) else none) = some r) : WellFormed r := by
  split at h
  · exact bind_check_sound h
  · simp at h

def mapRows (f : List Row → List Row) (r : Record) : Record := ⟨r.origin, f r.rows⟩

/-- No final-LF rule: an unterminated tail is a last row. -/
def decodeNoFinalLF (b : Bytes) : Option Record :=
  (parse (if (lines b).2 = [] then (lines b).1 else (lines b).1 ++ [(lines b).2])).bind (check wf)

theorem h4_no_final_lf : SoundOnly decodeNoFinalLF ∧ Collides decodeNoFinalLF :=
  ⟨fun _ _ h => bind_check_sound h,
   ⟨b0, b0.dropLast, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

def dropCR (l : Bytes) : Bytes := if l.getLast? = some CR then l.dropLast else l

/-- CRLF accepted: one CR before each LF is dropped. -/
def decodeCRLF (b : Bytes) : Option Record :=
  if (lines b).2 = [] then (parse ((lines b).1.map dropCR)).bind (check wf) else none

def b0crlf : Bytes := ((ident ++ z40) :: r0.rows.map rowLine).flatMap (· ++ [CR, LF])

theorem h4_crlf : SoundOnly decodeCRLF ∧ Collides decodeCRLF :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0crlf, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

def lower (c : UInt8) : UInt8 := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

/-- Uppercase hex accepted: digests are lowered before the check. -/
def decodeUpper (b : Bytes) : Option Record :=
  if (lines b).2 = [] then
    ((parse (lines b).1).map (mapRows (List.map fun x => (x.1, x.2.map lower)))).bind (check wf)
  else none

def b0upper : Bytes := encode ⟨z40, [(cargo, List.replicate 64 65), (lib, db)]⟩

theorem h4_upper_hex : SoundOnly decodeUpper ∧ Collides decodeUpper :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0upper, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Blank rows skipped. -/
def decodeSkipBlank (b : Bytes) : Option Record :=
  if (lines b).2 = [] then (parse ((lines b).1.filter fun l => !l.isEmpty)).bind (check wf)
  else none

def b0blank : Bytes := unlines [ident ++ z40, [], rowLine (cargo, da), rowLine (lib, db)]

theorem h4_blank_row : SoundOnly decodeSkipBlank ∧ Collides decodeSkipBlank :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0blank, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

def dropBlankTail (ls : List Bytes) : List Bytes := (ls.reverse.dropWhile List.isEmpty).reverse

/-- Trailing extra LFs accepted. -/
def decodeTrailingLF (b : Bytes) : Option Record :=
  if (lines b).2 = [] then (parse (dropBlankTail (lines b).1)).bind (check wf) else none

theorem h4_trailing_lf : SoundOnly decodeTrailingLF ∧ Collides decodeTrailingLF :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0 ++ [LF], r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Keep the last copy of each row. -/
def dedup : List Row → List Row
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

/-- Duplicate rows accepted. -/
def decodeDedup (b : Bytes) : Option Record :=
  if (lines b).2 = [] then ((parse (lines b).1).map (mapRows dedup)).bind (check wf) else none

def b0dup : Bytes := encode ⟨z40, [(cargo, da), (cargo, da), (lib, db)]⟩

theorem h4_duplicate : SoundOnly decodeDedup ∧ Collides decodeDedup :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0dup, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

def insertRow (x : Row) : List Row → List Row
  | [] => [x]
  | y :: ys => if lt x.1 y.1 then x :: y :: ys else y :: insertRow x ys

def sortRows : List Row → List Row
  | [] => []
  | x :: xs => insertRow x (sortRows xs)

/-- Unsorted rows accepted: rows are sorted before the check. -/
def decodeSort (b : Bytes) : Option Record :=
  if (lines b).2 = [] then ((parse (lines b).1).map (mapRows sortRows)).bind (check wf) else none

def b0swap : Bytes := encode ⟨z40, [(lib, db), (cargo, da)]⟩

theorem h4_unsorted : SoundOnly decodeSort ∧ Collides decodeSort :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0swap, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

def trimTab (d : Bytes) : Bytes :=
  ((d.dropWhile (· == TAB)).reverse.dropWhile (· == TAB)).reverse

/-- TAB runs between path and digest, and trailing TABs, accepted. Modelled on inputs
the README's shell observations record as accepted. -/
def decodeTabs (b : Bytes) : Option Record :=
  if (lines b).2 = [] then
    ((parse (lines b).1).map (mapRows (List.map fun x => (x.1, trimTab x.2)))).bind (check wf)
  else none

def b0tabs : Bytes :=
  unlines [ident ++ z40, cargo ++ TAB :: TAB :: da, rowLine (lib, db) ++ [TAB]]

theorem h4_shell_tabs : SoundOnly decodeTabs ∧ Collides decodeTabs :=
  ⟨fun _ _ h => sound_of_if h,
   ⟨b0, b0tabs, r0, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-! ### Finding: order and multiplicity are not codec rules over lists -/

def wfAnyOrder (r : Record) : Bool :=
  hexN 40 r.origin && !r.rows.isEmpty && r.rows.all rowOK

/-- Unsorted and duplicate rows accepted, kept as written. -/
def decodeAnyOrder : Bytes → Option Record := decodeBy wfAnyOrder

/-- Rows equal as sets: order and multiplicity ignored. -/
def sameRows (r₁ r₂ : Record) : Bool :=
  r₁.origin == r₂.origin && r₁.rows.all r₂.rows.contains && r₂.rows.all r₁.rows.contains

theorem sameRows_spec {r₁ r₂ : Record} (h : sameRows r₁ r₂ = true) :
    r₁.origin = r₂.origin ∧ ∀ x, x ∈ r₁.rows ↔ x ∈ r₂.rows := by
  simp only [sameRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.1, fun x => ⟨h.1.2 x, h.2 x⟩⟩

def rSwap : Record := ⟨z40, [(lib, db), (cargo, da)]⟩
def rDup : Record := ⟨z40, [(cargo, da), (cargo, da), (lib, db)]⟩

/-- Dropping the order rule keeps canonicity for list records; both witnesses collide
under the set reading `sameRows`, a model result. -/
theorem h4_order_finding :
    Canonical decodeAnyOrder ∧
    decodeAnyOrder b0 = some r0 ∧ decodeAnyOrder b0swap = some rSwap ∧
    decodeAnyOrder b0dup = some rDup ∧
    r0 ≠ rSwap ∧ r0 ≠ rDup ∧ sameRows r0 rSwap = true ∧ sameRows r0 rDup = true :=
  ⟨decodeBy_canonical wfAnyOrder, by decide +kernel⟩

/-- Rows equal up to permutation: order ignored, multiplicity kept. -/
def permRows (r₁ r₂ : Record) : Bool := r₁.origin == r₂.origin && r₁.rows.isPerm r₂.rows

theorem permRows_spec {r₁ r₂ : Record} (h : permRows r₁ r₂ = true) :
    r₁.origin = r₂.origin ∧ r₁.rows.Perm r₂.rows := by
  simp only [permRows, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at h
  exact h

/-- Up to permutation the reordered witness collides with `r0` and the duplicate witness
does not. -/
theorem h4_order_finding_perm : permRows r0 rSwap = true ∧ permRows r0 rDup = false := by
  decide +kernel

/-! ## H5: admission with an opaque digest -/

/-- The hex-shape hypothesis used below (only so pins are well formed) is satisfiable. -/
theorem hex_digest_exists : ∃ digest : Bytes → Bytes, ∀ c, hexN 64 (digest c) = true :=
  ⟨fun _ => da, fun _ => (by decide +kernel : hexN 64 da = true)⟩

section Admission

variable (digest : Bytes → Bytes)

/-- `(path, content)`. -/
abbrev Tree := List (Bytes × Bytes)

/-- Two-way path-set equality, and every pin row matches the tree at its path. -/
def Admits (pin : Record) (tree : Tree) : Prop :=
  (∀ p, (∃ d, (p, d) ∈ pin.rows) ↔ (∃ c, (p, c) ∈ tree)) ∧
  (∀ p d c, (p, d) ∈ pin.rows → (p, c) ∈ tree → digest c = d)

/-- One-way: pin rows are in the tree. -/
def AdmitsOneWay (pin : Record) (tree : Tree) : Prop :=
  (∀ p d, (p, d) ∈ pin.rows → ∃ c, (p, c) ∈ tree) ∧
  (∀ p d c, (p, d) ∈ pin.rows → (p, c) ∈ tree → digest c = d)

def lookup (p : Bytes) : List Row → Option Bytes
  | [] => none
  | (q, d) :: rs => if q = p then some d else lookup p rs

/-- Every read path is pinned, and every content at it has the pinned digest. -/
def Covered (pin : Record) (tree : Tree) (reads : List Bytes) : Prop :=
  ∀ p ∈ reads, ∃ d, lookup p pin.rows = some d ∧ ∀ c, (p, c) ∈ tree → digest c = d

theorem lookup_of_mem {p d : Bytes} : ∀ {rs : List Row}, (p, d) ∈ rs →
    ∃ d', lookup p rs = some d' ∧ (p, d') ∈ rs
  | [], h => by simp at h
  | (q, e) :: rs, h => by
    by_cases hq : q = p
    · subst hq; exact ⟨e, by simp [lookup], List.mem_cons_self⟩
    · have h' : (p, d) ∈ rs := by
        rcases List.mem_cons.mp h with h | h
        · cases h; exact absurd rfl hq
        · exact h
      obtain ⟨d', hl, hm⟩ := lookup_of_mem h'
      exact ⟨d', by simp [lookup, hq, hl], List.mem_cons_of_mem _ hm⟩

/-- H5. -/
theorem h5_admission {pin : Record} {tree : Tree} {reads : List Bytes}
    (h : Admits digest pin tree) (hr : ∀ p ∈ reads, ∃ c, (p, c) ∈ tree) :
    Covered digest pin tree reads := by
  intro p hp
  obtain ⟨d, hd⟩ := (h.1 p).2 (hr p hp)
  obtain ⟨d', hl, hm⟩ := lookup_of_mem hd
  exact ⟨d', hl, fun c hc => h.2 p d' c hm hc⟩

theorem cargo_ne_evil : cargo ≠ evil := by decide +kernel
theorem cargo_ne_lib : cargo ≠ lib := by decide +kernel

/-- H5, one-way variant refuted, for every digest that prints 64 hex digits: a tree
carrying an unpinned file passes, and the file's read is not covered. -/
theorem h5_one_way_refuted (hd : ∀ c, hexN 64 (digest c) = true) :
    ∃ pin tree reads, WellFormed pin ∧ AdmitsOneWay digest pin tree ∧
      (∀ p ∈ reads, ∃ c, (p, c) ∈ tree) ∧ ¬ Covered digest pin tree reads := by
  refine ⟨⟨z40, [(cargo, digest (ascii "a"))]⟩, [(cargo, ascii "a"), (evil, ascii "b")],
    [evil], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 : hexN 40 z40 = true := by decide +kernel
    have h2 : pathOK cargo = true := by decide +kernel
    simp [WellFormed, wf, rowOK, sorted, h1, h2, hd]
  · intro p d hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨ascii "a", by simp [hm.1]⟩
  · intro p d c hm hc
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [cargo_ne_evil] at hc
    rw [hc]
  · intro p hp
    simp only [List.mem_singleton] at hp
    exact ⟨ascii "b", by simp [hp]⟩
  · intro h
    obtain ⟨d, hl, _⟩ := h evil List.mem_cons_self
    simp [lookup, cargo_ne_evil] at hl

/-! ## H6: consistency, not admission -/

def pinOf (origin : Bytes) (tree : Tree) : Record :=
  ⟨origin, tree.map fun e => (e.1, digest e.2)⟩

theorem nodup_fst {p : Bytes} {a b : Bytes} : ∀ {l : Tree}, (l.map Prod.fst).Nodup →
    (p, a) ∈ l → (p, b) ∈ l → a = b
  | [], _, ha, _ => by simp at ha
  | (q, e) :: l, hu, ha, hb => by
    rw [List.map_cons, List.nodup_cons] at hu
    obtain ⟨hq, hu⟩ := hu
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact (Prod.mk.inj ha').2.trans (Prod.mk.inj hb').2.symm
    · exact absurd (List.mem_map.mpr ⟨(p, b), hb', (Prod.mk.inj ha').1⟩) hq
    · exact absurd (List.mem_map.mpr ⟨(p, a), ha', (Prod.mk.inj hb').1⟩) hq
    · exact nodup_fst hu ha' hb'

/-- H6: any tree with distinct paths is admitted by the pin computed from it. -/
theorem h6_every_tree_admits_its_pin (o : Bytes) {tree : Tree}
    (hu : (tree.map Prod.fst).Nodup) : Admits digest (pinOf digest o tree) tree := by
  constructor
  · intro p
    simp only [pinOf, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨q, c⟩, hm, rfl, _⟩; exact ⟨c, hm⟩
    · rintro ⟨c, hm⟩; exact ⟨_, (p, c), hm, rfl, rfl⟩
  · intro p d c hm hc
    simp only [pinOf, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨⟨q, c'⟩, hm', rfl, rfl⟩ := hm
    exact congrArg digest (nodup_fst hu hc hm')

def tree₀ : Tree := [(cargo, ascii "a"), (lib, ascii "b")]
def tree₁ : Tree := [(cargo, ascii "a"), (lib, ascii "c")]

/-- H6: for a digest with hex-shaped outputs, the pins computed from `tree₀` and `tree₁`
are well formed and each admits its own tree; the trees have the same paths and differ.
Whether the pins differ depends on the digest (`h6_pins_equal_iff`). -/
theorem h6_two_candidates (hd : ∀ c, hexN 64 (digest c) = true) :
    WellFormed (pinOf digest z40 tree₀) ∧ WellFormed (pinOf digest z40 tree₁) ∧
    Admits digest (pinOf digest z40 tree₀) tree₀ ∧ Admits digest (pinOf digest z40 tree₁) tree₁ ∧
    tree₀.map Prod.fst = tree₁.map Prod.fst ∧ tree₀ ≠ tree₁ := by
  have h1 : hexN 40 z40 = true := by decide +kernel
  have h2 : pathOK cargo = true := by decide +kernel
  have h3 : pathOK lib = true := by decide +kernel
  have h4 : lt cargo lib = true := by decide +kernel
  refine ⟨?_, ?_, h6_every_tree_admits_its_pin digest z40 (by decide +kernel),
    h6_every_tree_admits_its_pin digest z40 (by decide +kernel), rfl, by decide +kernel⟩ <;>
  simp [WellFormed, wf, pinOf, tree₀, tree₁, rowOK, sorted, h1, h2, h3, h4, hd]

/-- The pins computed from `tree₀` and `tree₁` are equal exactly when the two contents
of `src/lib.rs` have equal digests. No hypothesis on `digest`. -/
theorem h6_pins_equal_iff :
    pinOf digest z40 tree₀ = pinOf digest z40 tree₁ ↔ digest (ascii "b") = digest (ascii "c") := by
  simp [pinOf, tree₀, tree₁]

/-- A hash `H` of the pin bytes separates the two computed pins, under three
hypotheses: digests have hex-shaped outputs (`hd`), the two contents of `src/lib.rs`
have different digests (`hne`), and `H` does not collide on the two pin strings
(`hnc`). -/
theorem h6_protected_pin_separates {α : Sort _} (H : Bytes → α)
    (hd : ∀ c, hexN 64 (digest c) = true) (hne : digest (ascii "b") ≠ digest (ascii "c"))
    (hnc : H (encode (pinOf digest z40 tree₀)) = H (encode (pinOf digest z40 tree₁)) →
      encode (pinOf digest z40 tree₀) = encode (pinOf digest z40 tree₁)) :
    H (encode (pinOf digest z40 tree₀)) ≠ H (encode (pinOf digest z40 tree₁)) := by
  obtain ⟨w₀, w₁, _⟩ := h6_two_candidates digest hd
  intro h
  have := encode_injective w₀ w₁ (hnc h)
  simp [pinOf, tree₀, tree₁] at this
  exact hne this

end Admission

/-! ## Authentication, unique reading, renewal

Kept apart. Authentication: a hash that does not collide on two strings tells them
apart. Unique reading: every decoder obeying stated laws reads given bytes alike.
Renewal: re-encoding the reading gives back the bytes. -/

/-- Completeness: the encoding of a well-formed record is read back as that record. -/
def Complete (d : Bytes → Option Record) : Prop := ∀ r, WellFormed r → d (encode r) = some r

/-- The two laws: accepted records are well formed and re-encode to the input; the
encoding of a well-formed record is read back. -/
def Conforms (d : Bytes → Option Record) : Prop := SoundOnly d ∧ Canonical d ∧ Complete d

/-- Authentication. If `H` does not collide on `b₁`, `b₂`, equal hashes give equal bytes
and, for any decoder, equal readings. Uses neither H1 nor H2. -/
theorem authentication {α : Sort _} (H : Bytes → α) (d : Bytes → Option Record)
    {b₁ b₂ : Bytes} (hnc : H b₁ = H b₂ → b₁ = b₂) (h : H b₁ = H b₂) :
    b₁ = b₂ ∧ d b₁ = d b₂ :=
  ⟨hnc h, congrArg d (hnc h)⟩

/-- Authentication needs no `Canonical` decoder: `decodeTabs` reads `b0` and `b0tabs`
alike, yet a hash that does not collide on them tells them apart. -/
theorem authentication_without_canonicity {α : Sort _} (H : Bytes → α)
    (hnc : H b0tabs = H b0 → b0tabs = b0) :
    decodeTabs b0tabs = decodeTabs b0 ∧ H b0tabs ≠ H b0 :=
  ⟨by decide +kernel, fun h => absurd (hnc h) (by decide +kernel)⟩

theorem decode_complete : Complete decode := fun _ h => h2_complete h

theorem decode_conforms : Conforms decode :=
  ⟨decode_soundOnly, fun _ _ h => h1_canonical h, decode_complete⟩

/-- The two laws determine the decoder on every input. -/
theorem conforming_unique {d : Bytes → Option Record} (hd : Conforms d) : d = decode := by
  funext b
  cases h : d b with
  | some r =>
    rw [← hd.2.1 b r h, h2_complete (hd.1 b r h)]
  | none =>
    cases h' : decode b with
    | none => rfl
    | some r =>
      have := hd.2.2 r (decode_soundOnly b r h')
      rw [h1_canonical h', h] at this
      simp at this

/-- Two conforming decoders agree on every input. -/
theorem conforming_agree {d₁ d₂ : Bytes → Option Record} (h₁ : Conforms d₁)
    (h₂ : Conforms d₂) (b : Bytes) : d₁ b = d₂ b := by
  rw [conforming_unique h₁, conforming_unique h₂]

/-- Checks nothing after parsing. -/
def decodeAny : Bytes → Option Record := decodeBy fun _ => true

/-- `Canonical` alone does not give well-formed records: `decodeAny` is canonical and
accepts the identity text and LF as a record with empty origin and no rows. -/
theorem canonical_not_sound :
    Canonical decodeAny ∧ decodeAny (ident ++ [LF]) = some ⟨[], []⟩ ∧
    ¬ WellFormed ⟨[], []⟩ :=
  ⟨decodeBy_canonical _, by decide +kernel, by decide +kernel⟩

/-- Off the encodings of well-formed records, soundness and completeness do not fix a
reading: some sound and complete decoder accepts `b` while `decode` refuses it. -/
theorem reading_undetermined_off_encodings {b : Bytes}
    (hb : ∀ r, WellFormed r → encode r ≠ b) :
    ∃ d, SoundOnly d ∧ Complete d ∧ d b = some r0 ∧ decode b = none := by
  refine ⟨fun x => if x = b then some r0 else decode x, ?_, ?_, by simp, ?_⟩
  · intro x r h
    by_cases hx : x = b
    · simp only [hx, if_pos] at h; cases h; exact r0_wf
    · simp only [hx, if_neg, not_false_eq_true] at h; exact decode_soundOnly x r h
  · intro r hr
    simp [hb r hr, h2_complete hr]
  · cases h : decode b with
    | none => rfl
    | some r => exact absurd (h1_canonical h) (hb r (decode_soundOnly b r h))

theorem decodeLax_complete : Complete decodeLax := by
  intro r h
  obtain ⟨hl, hp⟩ := encode_frames h
  simp [decodeLax, hl, hp, check, show wf r = true from h]

theorem decodeNoFinalLF_complete : Complete decodeNoFinalLF := by
  intro r h
  obtain ⟨hl, hp⟩ := encode_frames h
  simp [decodeNoFinalLF, hl, hp, check, show wf r = true from h]

def mainRs : Bytes := ascii "src/main.rs"

/-- `b0` plus an unterminated row for `src/main.rs`, which sorts after `src/lib.rs`. -/
def bHidden : Bytes := b0 ++ mainRs ++ TAB :: da

def rHidden : Record := ⟨z40, [(cargo, da), (lib, db), (mainRs, da)]⟩

/-- A parser differential on authenticated bytes: for any `b` whose hash equals that of
`bHidden`, with no collision between them, `decodeNoFinalLF` reads three rows,
`decodeLax` two, and `decode` refuses. The third row has no digest in the second
reading. -/
theorem authenticated_differential {α : Sort _} (H : Bytes → α) {b : Bytes}
    (hnc : H b = H bHidden → b = bHidden) (hb : H b = H bHidden) :
    decodeNoFinalLF b = some rHidden ∧ decodeLax b = some r0 ∧ decode b = none ∧
    (mainRs, da) ∈ rHidden.rows ∧ lookup mainRs r0.rows = none := by
  rw [hnc hb]
  decide +kernel

/-- Renewal: re-encoding what `decode` accepted gives back the bytes, hence any hash of
them. No hash hypothesis; this is H1. -/
theorem renewal {α : Sort _} (H : Bytes → α) {b : Bytes} {r : Record}
    (h : decode b = some r) : H (encode r) = H b := by
  rw [h1_canonical h]

/-- Renewal fails for `decodeTabs`: it accepts `b0tabs` as `r0`, and a hash that does not
collide on `encode r0` and `b0tabs` tells the re-encoding from the accepted bytes. -/
theorem renewal_fails_without_canonicity {α : Sort _} (H : Bytes → α)
    (hnc : H (encode r0) = H b0tabs → encode r0 = b0tabs) :
    decodeTabs b0tabs = some r0 ∧ H (encode r0) ≠ H b0tabs :=
  ⟨by decide +kernel, fun h => absurd (hnc h) (by decide +kernel)⟩

/-- `Settled b`: every two sound and complete decoders read `b` alike, and every such
reading re-encodes to `b`. No hash involved; authentication is separate. -/
def Settled (b : Bytes) : Prop :=
  (∀ d₁ d₂, SoundOnly d₁ → Complete d₁ → SoundOnly d₂ → Complete d₂ → d₁ b = d₂ b) ∧
  (∀ d r, SoundOnly d → Complete d → d b = some r → encode r = b)

/-- `b` is the encoding of some well-formed record exactly when `decode` accepts it. -/
theorem encodes_wellFormed_iff_decodes (b : Bytes) :
    (∃ r, WellFormed r ∧ encode r = b) ↔ ∃ r, decode b = some r := by
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, h2_complete hr⟩
  · rintro ⟨r, h⟩; exact ⟨r, decode_soundOnly b r h, h1_canonical h⟩

/-- Bytes are settled exactly when `decode` accepts them. No hypothesis. -/
theorem settled_iff_decode_accepts (b : Bytes) : Settled b ↔ ∃ r, decode b = some r := by
  rw [← encodes_wellFormed_iff_decodes]
  constructor
  · intro ⟨hread, _⟩
    apply Classical.byContradiction
    intro hno
    obtain ⟨d, hs, hc, hd, hdec⟩ :=
      reading_undetermined_off_encodings (b := b) fun r hr he => hno ⟨r, hr, he⟩
    have := hread d decode hs hc decode_soundOnly decode_complete
    rw [hd, hdec] at this
    simp at this
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun d₁ d₂ _ h₁ _ h₂ => by rw [h₁ r hr, h₂ r hr], ?_⟩
    intro d r' _ hc h
    rw [hc r hr] at h
    cases h
    rfl

/-- Approval through a decoder that is canonical but not sound can accept bytes that are
not settled: `decodeAny` accepts `ident ++ [LF]`, which `decode` refuses. -/
theorem canonical_approval_not_settled :
    decodeAny (ident ++ [LF]) = some ⟨[], []⟩ ∧ decode (ident ++ [LF]) = none ∧
    ¬ Settled (ident ++ [LF]) := by
  have hd : decode (ident ++ [LF]) = none := by decide +kernel
  refine ⟨by decide +kernel, hd, fun h => ?_⟩
  obtain ⟨r, hr⟩ := (settled_iff_decode_accepts _).1 h
  rw [hd] at hr
  cases hr

/-- Approval through a decoder that is both sound and canonical (for example `decode`)
yields a well-formed record, `decode`'s reading, and settled bytes. -/
theorem approval_sound_canonical {d : Bytes → Option Record} (hs : SoundOnly d)
    (hc : Canonical d) {b : Bytes} {r : Record} (h : d b = some r) :
    WellFormed r ∧ decode b = some r ∧ Settled b := by
  have hw := hs b r h
  have he := hc b r h
  have hdec : decode b = some r := by rw [← he]; exact h2_complete hw
  exact ⟨hw, hdec, (settled_iff_decode_accepts b).2 ⟨r, hdec⟩⟩

/-- End to end: a candidate `b` with the hash of approved bytes `b₀` that `decode`
accepts as `r₀`, with no collision between `b` and `b₀`, is read as `r₀` by every
complete decoder, and `r₀` re-encodes to `b`. -/
theorem approved_reading {α : Sort _} (H : Bytes → α) {b b₀ : Bytes} {r₀ : Record}
    (hnc : H b = H b₀ → b = b₀) (hh : H b = H b₀) (h₀ : decode b₀ = some r₀)
    {d : Bytes → Option Record} (hc : Complete d) :
    d b = some r₀ ∧ encode r₀ = b := by
  have hb := hnc hh
  subst hb
  have he := h1_canonical h₀
  refine ⟨?_, he⟩
  rw [← he]
  exact hc r₀ (decode_soundOnly _ r₀ h₀)

/-- Two sound and complete decoders in this file read `bHidden` differently. -/
theorem bHidden_not_settled : ¬ Settled bHidden := by
  intro ⟨hread, _⟩
  have := hread decodeNoFinalLF decodeLax h4_no_final_lf.1 decodeNoFinalLF_complete
    decodeLax_soundOnly decodeLax_complete
  revert this
  decide +kernel

/-! ## Embedded pins

`slicePin`: embedded sample pin for the merci gate slice (860 bytes).
`devPin`: embedded sample dev pin refused by `decode` (706 bytes). Neither is
read from disk; a later edit to any on-disk pin file is not covered. -/

def slicePin : Bytes :=
  ascii "# merci compiled surface (Cargo.toml and src/), identified by the repository commit; imported from https://github.com/LupumLabs/marcellus commit 34c597f8077c627a81b8b485f74e803fc76bb28d\n" ++
  ascii "Cargo.toml\t543fb5a0161d34c8d6f100071685ceefea90db0aeaf3ff0031b90b82de6a61d1\n" ++
  ascii "src/correspondence.rs\teb0c02fba0ea533d08a952cedb6c7694ca7d0477fac74bb2a945535ab9b4817b\n" ++
  ascii "src/correspondence/budget.rs\t38fe0f35b044d658349f9e4d365d8bdcd2a6eb2557266938d003cd5fd20292e4\n" ++
  ascii "src/correspondence/tests.rs\t36b09933e66b59800c993587f0506271ea1acde4d8c7fe4a296a678aba31f674\n" ++
  ascii "src/lib.rs\t399ebd89c1374087b81c4db6311cf7ca18c15316a620cd8cb2a7a1f75c26725d\n" ++
  ascii "src/reconcile.rs\t5d3899dc8895f5dbeb225a71888870472923bc231c3bf278d1e0a562d1244b36\n" ++
  ascii "src/reconcile/tests.rs\td16abd21e248feeb43145bf417ebacc3df857249f6ad017225b1c05258e51b8f\n" ++
  ascii "src/tests.rs\tf273dcc681c2941ccc0911c3d4b55dcf1e0c23a068c8921f0a256dce228dfe97\n"

theorem slice_pin_length : slicePin.length = 860 := by decide +kernel

/-- The embedded slice pin decodes to 8 rows and re-encodes to itself. -/
theorem slice_pin_round_trip :
    (decode slicePin).map (·.rows.length) = some 8 ∧
    (decode slicePin).map encode = some slicePin := by
  decide +kernel

def devPin : Bytes :=
  ascii "# marcellus-audit commit 34c597f8077c627a81b8b485f74e803fc76bb28d from https://github.com/LupumLabs/marcellus\n" ++
  ascii "Cargo.toml\t0ded89862c6af44e7779882af080f2ea5c2876a79a20ace314478b3efbd3bfbd\n" ++
  ascii "src/correspondence/budget.rs\t38fe0f35b044d658349f9e4d365d8bdcd2a6eb2557266938d003cd5fd20292e4\n" ++
  ascii "src/correspondence/tests.rs\t36b09933e66b59800c993587f0506271ea1acde4d8c7fe4a296a678aba31f674\n" ++
  ascii "src/correspondence.rs\teb0c02fba0ea533d08a952cedb6c7694ca7d0477fac74bb2a945535ab9b4817b\n" ++
  ascii "src/lib.rs\tbd457b08641a871eb6564c8ebb07aebb06ee09f0da4f450e0d547686076ca364\n" ++
  ascii "src/reconcile/tests.rs\t13b112e706132b458404badb321b5488a9da81672569b174d37e3e7bd470ef44\n" ++
  ascii "src/reconcile.rs\t04a54fa37516fae5bd2de801e7cd6758e65e19ef1cd1747440aefdbc69903c12\n"

theorem dev_pin_length : devPin.length = 706 := by decide +kernel

/-- The embedded dev pin is refused by `decode`. Its unterminated tail is empty;
stripping `ident` from its first line fails; its other lines parse to seven rows, each
well formed, not in byte order. -/
theorem dev_pin_refused :
    decode devPin = none ∧ (lines devPin).2 = [] ∧
    (lines devPin).1.head?.bind (stripPrefix ident) = none ∧
    (parseRows (lines devPin).1.tail).map (fun rs => (rs.length, rs.all rowOK, sorted rs)) =
      some (7, true, false) := by
  decide +kernel

end PinCodec

#print axioms PinCodec.h0_refuted
#print axioms PinCodec.h0_hidden_row
#print axioms PinCodec.h1_canonical
#print axioms PinCodec.decodeBy_canonical
#print axioms PinCodec.h2_complete
#print axioms PinCodec.h3_injective
#print axioms PinCodec.h3_digest_binds
#print axioms PinCodec.encode_injective
#print axioms PinCodec.h4_no_final_lf
#print axioms PinCodec.h4_crlf
#print axioms PinCodec.h4_upper_hex
#print axioms PinCodec.h4_blank_row
#print axioms PinCodec.h4_trailing_lf
#print axioms PinCodec.h4_duplicate
#print axioms PinCodec.h4_unsorted
#print axioms PinCodec.h4_shell_tabs
#print axioms PinCodec.h4_order_finding
#print axioms PinCodec.h4_order_finding_perm
#print axioms PinCodec.h5_admission
#print axioms PinCodec.hex_digest_exists
#print axioms PinCodec.h5_one_way_refuted
#print axioms PinCodec.h6_every_tree_admits_its_pin
#print axioms PinCodec.h6_two_candidates
#print axioms PinCodec.h6_pins_equal_iff
#print axioms PinCodec.h6_protected_pin_separates
#print axioms PinCodec.authentication
#print axioms PinCodec.authentication_without_canonicity
#print axioms PinCodec.conforming_unique
#print axioms PinCodec.conforming_agree
#print axioms PinCodec.canonical_not_sound
#print axioms PinCodec.reading_undetermined_off_encodings
#print axioms PinCodec.authenticated_differential
#print axioms PinCodec.renewal
#print axioms PinCodec.renewal_fails_without_canonicity
#print axioms PinCodec.encodes_wellFormed_iff_decodes
#print axioms PinCodec.settled_iff_decode_accepts
#print axioms PinCodec.canonical_approval_not_settled
#print axioms PinCodec.approval_sound_canonical
#print axioms PinCodec.approved_reading
#print axioms PinCodec.bHidden_not_settled
#print axioms PinCodec.slice_pin_round_trip
#print axioms PinCodec.dev_pin_refused

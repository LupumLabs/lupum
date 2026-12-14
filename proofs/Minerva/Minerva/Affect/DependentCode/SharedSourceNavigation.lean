import Minerva.Affect.DependentCode.SharedSourceDenotation

/-! Concrete words retain all cuts, including live prefixes above empty tails. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

def parseSite (code : Scheduled.Code) (word : List SiteTag) :
    Option (Scheduled.Site code × List SiteTag) :=
  match code, word with
  | .emit _ _, .emit :: rest => some ⟨.emit, rest⟩
  | .choice first _, .left :: rest =>
      (parseSite first rest).map fun found => ⟨.left found.1, found.2⟩
  | .choice _ second, .right :: rest =>
      (parseSite second rest).map fun found => ⟨.right found.1, found.2⟩
  | .gate _ child, .gate :: rest =>
      (parseSite child rest).map fun found => ⟨.gate found.1, found.2⟩
  | .joinCaptured children, .capture index :: rest =>
      if bound : index < children.length then
        (parseSite (children.get ⟨index, bound⟩).2 rest).map fun found =>
          ⟨.captured ⟨index, bound⟩ found.1, found.2⟩
      else none
  | _, _ => none
termination_by word.length

theorem parseSite_word {code : Scheduled.Code} (site : Scheduled.Site code) (rest : List SiteTag) :
    parseSite code (siteWord site ++ rest) = some (site, rest) := by
  induction site with
  | emit => simp [siteWord, parseSite]
  | left inner ih => simp [siteWord, parseSite, ih]
  | right inner ih => simp [siteWord, parseSite, ih]
  | gate inner ih => simp [siteWord, parseSite, ih]
  | captured index inner ih =>
      simp only [List.get_eq_getElem] at ih
      simp [siteWord, parseSite, index.isLt, ih]

theorem parseSite_sound (code : Scheduled.Code) (word : List SiteTag)
    (site : Scheduled.Site code) (rest : List SiteTag)
    (parsed : parseSite code word = some (site, rest)) : word = siteWord site ++ rest := by
  cases word with
  | nil => cases code <;> simp [parseSite] at parsed
  | cons tag tail =>
      cases code with
      | empty => simp [parseSite] at parsed
      | emit release expression =>
          cases tag <;> simp [parseSite] at parsed
          rcases parsed with ⟨rfl, rfl⟩
          rfl
      | choice first second =>
          cases tag with
          | left =>
              simp only [parseSite] at parsed
              obtain ⟨found, retained, same⟩ := Option.map_eq_some_iff.mp parsed
              rcases Prod.mk.inj same with ⟨rfl, rfl⟩
              exact congrArg (List.cons .left) (parseSite_sound first tail _ _ retained)
          | right =>
              simp only [parseSite] at parsed
              obtain ⟨found, retained, same⟩ := Option.map_eq_some_iff.mp parsed
              rcases Prod.mk.inj same with ⟨rfl, rfl⟩
              exact congrArg (List.cons .right) (parseSite_sound second tail _ _ retained)
          | gate | capture _ | emit => simp [parseSite] at parsed
      | gate release child =>
          cases tag with
          | gate =>
              simp only [parseSite] at parsed
              obtain ⟨found, retained, same⟩ := Option.map_eq_some_iff.mp parsed
              rcases Prod.mk.inj same with ⟨rfl, rfl⟩
              exact congrArg (List.cons .gate) (parseSite_sound child tail _ _ retained)
          | left | right | capture _ | emit => simp [parseSite] at parsed
      | joinCaptured children =>
          cases tag with
          | capture index =>
              simp only [parseSite] at parsed
              split at parsed
              · obtain ⟨found, retained, same⟩ := Option.map_eq_some_iff.mp parsed
                rcases Prod.mk.inj same with ⟨rfl, rfl⟩
                exact congrArg (List.cons _) (parseSite_sound _ tail _ _ retained)
              · cases parsed
          | left | right | gate | emit => simp [parseSite] at parsed
termination_by word.length

theorem siteWord_injective {code : Scheduled.Code} :
    Function.Injective (siteWord (code := code)) := by
  intro first second same
  have parsed := parseSite_word first []
  rw [same, parseSite_word] at parsed
  exact congrArg Prod.fst (Option.some.inj parsed).symm

theorem siteWord_nonempty {code : Scheduled.Code} (site : Scheduled.Site code) :
    siteWord site ≠ [] := by cases site <;> simp [siteWord]

def tokenWord : {ctx : Context} → {code : Nested.Code} → {formed : Nested.Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Nested.Supplied formed snapshot) →
      supplied.Token → List SiteTag
  | _, _, _, _, .done _, _ => []
  | _, _, _, _, .call _ _ _ _ _ _ next, token =>
      siteWord token.1 ++ tokenWord (next token.1) token.2

def parseToken : {ctx : Context} → {code : Nested.Code} → {formed : Nested.Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Nested.Supplied formed snapshot) →
      List SiteTag → Option (supplied.Token × List SiteTag)
  | _, _, _, _, .done _, word => some ((), word)
  | _, _, _, _, .call _ _ _ _ actual _ next, word =>
      match parseSite actual.raw word with
      | none => none
      | some (site, rest) =>
          (parseToken (next site) rest).map fun found => (⟨site, found.1⟩, found.2)

theorem parseToken_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (token : supplied.Token) (rest : List SiteTag) :
    parseToken supplied (tokenWord supplied token ++ rest) = some (token, rest) := by
  induction supplied with
  | done => cases token; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      rcases token with ⟨site, tail⟩
      simp only [tokenWord, List.append_assoc, parseToken, parseSite_word]
      rw [ih]
      rfl

theorem parseToken_sound {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (word : List SiteTag) (token : supplied.Token) (rest : List SiteTag)
    (parsed : parseToken supplied word = some (token, rest)) :
    word = tokenWord supplied token ++ rest := by
  induction supplied generalizing word rest with
  | done =>
      cases token
      cases parsed
      rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      simp only [parseToken] at parsed
      cases parent : parseSite actual.raw word with
      | none => simp [parent] at parsed
      | some found =>
          rcases found with ⟨site, after⟩
          rw [parent] at parsed
          obtain ⟨found, retained, same⟩ := Option.map_eq_some_iff.mp parsed
          cases same
          rw [parseSite_sound _ _ _ _ parent, ih site after found.1 found.2 retained]
          simp [tokenWord, List.append_assoc]

theorem tokenWord_injective {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) :
    Function.Injective (tokenWord supplied) := by
  intro first second same
  have parsed := parseToken_word supplied first []
  rw [same, parseToken_word] at parsed
  exact congrArg Prod.fst (Option.some.inj parsed).symm

inductive Tag where
  | site (tag : SiteTag)
  | stop
  deriving DecidableEq, Repr

structure Address where
  scope : Nat
  cut : Nat
  tags : List Tag
  deriving DecidableEq, Repr

def packWord (word : List SiteTag) : List Tag := word.map Tag.site ++ [.stop]

def unpackWord : List Tag → Option (List SiteTag)
  | [.stop] => some []
  | .site tag :: rest => (unpackWord rest).map (tag :: ·)
  | _ => none

theorem unpack_packWord (word : List SiteTag) : unpackWord (packWord word) = some word := by
  induction word with
  | nil => rfl
  | cons tag rest ih =>
      change (unpackWord (packWord rest)).map (tag :: ·) = some (tag :: rest)
      rw [ih]
      rfl

theorem unpackWord_sound (tags : List Tag) (word : List SiteTag)
    (parsed : unpackWord tags = some word) : tags = packWord word := by
  cases tags with
  | nil => cases parsed
  | cons tag tail =>
      cases tag with
      | stop =>
          cases tail with
          | nil => cases parsed; rfl
          | cons _ _ => cases parsed
      | site tag =>
          simp only [unpackWord] at parsed
          obtain ⟨rest, retained, same⟩ := Option.map_eq_some_iff.mp parsed
          cases same
          simpa [packWord] using congrArg (List.cons (.site tag))
            (unpackWord_sound tail rest retained)
termination_by tags.length

def encodeCut {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (scope depth : Nat) (token : (supplied.take depth).Token) : Address :=
  ⟨scope, depth, packWord (tokenWord (supplied.take depth) token)⟩

def decodeCut {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (scope : Nat) (address : Address) : Option (supplied.take address.cut).Token :=
  if address.scope = scope then
    match unpackWord address.tags with
    | none => none
    | some word =>
        match parseToken (supplied.take address.cut) word with
        | some (token, []) => some token
        | _ => none
  else none

theorem decode_encodeCut {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (scope depth : Nat) (token : (supplied.take depth).Token) :
    decodeCut supplied scope (encodeCut supplied scope depth token) = some token := by
  have parsed : parseToken (supplied.take depth) (tokenWord (supplied.take depth) token) =
      some (token, []) := by simpa using parseToken_word (supplied.take depth) token []
  simp [decodeCut, encodeCut, unpack_packWord, parsed]

theorem encode_decodeCut {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (scope : Nat) (address : Address) (token : (supplied.take address.cut).Token)
    (decoded : decodeCut supplied scope address = some token) :
    encodeCut supplied scope address.cut token = address := by
  unfold decodeCut at decoded
  split at decoded
  · rename_i same
    cases unpacked : unpackWord address.tags with
    | none => simp [unpacked] at decoded
    | some word =>
        rw [unpacked] at decoded
        cases parsed : parseToken (supplied.take address.cut) word with
        | none => simp [parsed] at decoded
        | some found =>
            rcases found with ⟨value, rest⟩
            cases rest with
            | cons _ _ => simp [parsed] at decoded
            | nil =>
                simp only [parsed, Option.some.injEq] at decoded
                cases decoded
                have exactWord := parseToken_sound (supplied.take address.cut) word token [] parsed
                have tags := unpackWord_sound address.tags word unpacked
                cases address
                simp_all [encodeCut, List.append_nil]
  · cases decoded

def reassociateSupplied : {ctx : Context} → {code : Nested.Code} →
    {formed : Nested.Formed ctx code} → {snapshot : LawfulPackets ctx} →
    (supplied : Nested.Supplied formed snapshot) → Nested.Supplied formed snapshot
  | _, _, _, _, .done snapshot => .done snapshot
  | _, _, _, _, .call annotation prescribed body snapshot actual compatible next =>
      (Supplied.call annotation prescribed body snapshot actual compatible next).reassociateHead

def reassociateTransport {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) :
    supplied.Transport (reassociateSupplied supplied) :=
  match supplied with
  | .done snapshot => Supplied.Transport.refl (.done snapshot)
  | .call annotation prescribed body snapshot actual compatible next =>
      (Supplied.call annotation prescribed body snapshot actual compatible next).reassociateHeadTransport

theorem reassociate_cut_final {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (depth : Nat) (token : (supplied.take depth).Token) :
    ((reassociateSupplied supplied).take depth).final
        ((reassociateTransport supplied).cutEquiv depth token) = (supplied.take depth).final token :=
  (reassociateTransport supplied).cut_final depth token

theorem reassociate_cut_naturality {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (bound : first ≤ second) (token : (supplied.take second).Token) :
    (reassociateSupplied supplied).restrictCut first second bound
        ((reassociateTransport supplied).cutEquiv second token) =
      (reassociateTransport supplied).cutEquiv first (supplied.restrictCut first second bound token) :=
  (reassociateTransport supplied).naturality bound token

theorem reassociate_cut_query {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (depth endpoint : Nat) :
    ((supplied.take depth).bank.query endpoint).map ((reassociateTransport supplied).cutEquiv depth) =
      ((reassociateSupplied supplied).take depth).bank.query endpoint := by
  rw [← Bank.query_map, (reassociateTransport supplied).cut_bank]

noncomputable def Source.reassociated (source : Source) (valid : source.Valid) :=
  reassociateSupplied (source.denote valid)

noncomputable def Source.headTransport (source : Source) (valid : source.Valid) :
    (source.denote valid).Transport (source.reassociated valid) :=
  reassociateTransport (source.denote valid)

theorem Source.codeFrom_depth (source : Source) (fuel index : Nat) :
    (source.codeFrom fuel index).depth = fuel := by
  induction fuel generalizing index with
  | zero => rfl
  | succ fuel ih => simp [Source.codeFrom, Nested.Code.depth, ih]

theorem restrictCut_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (bound : first ≤ second) (token : (supplied.take second).Token) :
    (tokenWord (supplied.take first) (supplied.restrictCut first second bound token)).IsPrefix
      (tokenWord (supplied.take second) token) := by
  induction supplied generalizing first second with
  | done => exact ⟨[], rfl⟩
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases first with
      | zero => exact ⟨_, rfl⟩
      | succ first =>
          cases second with
          | zero => omega
          | succ second =>
              obtain ⟨suffix, same⟩ := ih token.1 first second (Nat.le_of_succ_le_succ bound) token.2
              exact ⟨suffix, by simpa [tokenWord, Supplied.take, Supplied.restrictCut,
                List.append_assoc] using congrArg (List.append (siteWord token.1)) same⟩

theorem decodeCut_scope {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (scope : Nat) (address : Address) (different : address.scope ≠ scope) :
    decodeCut supplied scope address = none := by simp [decodeCut, different]

def fullCutEquiv {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot) :
    (depth : Nat) → code.depth ≤ depth → (supplied.take depth).Token ≃ supplied.Token :=
  match supplied with
  | .done _ => fun _ _ => Equiv.refl _
  | .call _ _ _ _ _ _ next => by
      intro depth full
      cases depth with
      | zero => simp [Nested.Code.depth] at full
      | succ depth =>
          exact Equiv.sigmaCongrRight (fun site => fullCutEquiv (next site) depth
            (Nat.le_of_succ_le_succ full))

theorem fullCutEquiv_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (depth : Nat) (full : code.depth ≤ depth) (token : (supplied.take depth).Token) :
    tokenWord supplied (fullCutEquiv supplied depth full token) =
      tokenWord (supplied.take depth) token := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => simp [Nested.Code.depth] at full
      | succ depth =>
          exact congrArg (List.append (siteWord token.1))
            (ih token.1 depth (Nat.le_of_succ_le_succ full) token.2)

theorem fullCutEquiv_cut {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (depth : Nat) (full : code.depth ≤ depth) (token : supplied.Token) :
    fullCutEquiv supplied depth full (supplied.cut depth token) = token := by
  induction supplied generalizing depth with
  | done => cases token; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => simp [Nested.Code.depth] at full
      | succ depth =>
          exact Sigma.ext rfl (heq_of_eq (ih token.1 depth (Nat.le_of_succ_le_succ full) token.2))

theorem restrictCut_stable_word {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Nested.Supplied formed snapshot)
    (first second : Nat) (bound : first ≤ second) (full : code.depth ≤ first)
    (token : (supplied.take second).Token) :
    tokenWord (supplied.take first) (supplied.restrictCut first second bound token) =
      tokenWord (supplied.take second) token := by
  induction supplied generalizing first second with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases first with
      | zero => simp [Nested.Code.depth] at full
      | succ first =>
          cases second with
          | zero => omega
          | succ second =>
              exact congrArg (List.append (siteWord token.1))
                (ih token.1 first second (Nat.le_of_succ_le_succ bound)
                  (Nat.le_of_succ_le_succ full) token.2)


theorem Cursor.advance_history {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (cursor.callData valid bound).menu)) :
    (cursor.advance valid bound site).history = cursor.history ++ [⟨cursor.plan, siteWord site⟩] := rfl

theorem Cursor.advance_plan {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (cursor.callData valid bound).menu)) :
    (cursor.advance valid bound site).plan =
      (cursor.route valid bound
        (((source.levelRecord index).actualShape (cursor.callData valid bound).menu).slot site)).eval
        (cursor.history ++ [⟨cursor.plan, siteWord site⟩]) := rfl

theorem Cursor.currentSite_valid {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (cursor.callData valid bound).menu)) : source.siteKeyAt index ⟨cursor.plan, siteWord site⟩ := by
  exact ⟨source.planRecord index cursor.plan cursor.position, source.levelRecord index,
    (cursor.callData valid bound).menu, (cursor.callData valid bound).routes,
    source.planRecord_lookup index cursor.plan cursor.position,
    source.planRecord_level index cursor.plan cursor.position,
    (cursor.callData valid bound).kind, source.levelRecord_lookup index bound,
    ((source.levelRecord index).actualShape (cursor.callData valid bound).menu).parse_siteWord site⟩

def Cursor.HistoryValid {source : Source} {index : Nat} (cursor : Cursor source index) : Prop :=
  ∀ prior key, cursor.history[prior]? = some key → source.siteKeyAt prior key

theorem Cursor.initial_historyValid (source : Source) (valid : source.Valid) :
    (Cursor.initial source valid).HistoryValid := by
  intro prior key lookup
  simp [Cursor.initial] at lookup

theorem Cursor.advance_historyValid {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (historyValid : cursor.HistoryValid)
    (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (cursor.callData valid bound).menu)) : (cursor.advance valid bound site).HistoryValid := by
  intro prior key lookup
  rw [cursor.advance_history valid bound site] at lookup
  by_cases before : prior < cursor.history.length
  · exact historyValid prior key (by simpa [List.getElem?_append, before] using lookup)
  · have after : prior - cursor.history.length = 0 := by
      have found : [SiteKey.mk cursor.plan (siteWord site)][prior - cursor.history.length]? = some key := by
        simpa [List.getElem?_append, before] using lookup
      cases remaining : prior - cursor.history.length with
      | zero => rfl
      | succ rest => simp [remaining] at found
    have position : prior = index := by rw [cursor.length] at before after; omega
    have selected : key = ⟨cursor.plan, siteWord site⟩ := by
      simpa [List.getElem?_append, before, after] using lookup.symm
    rw [position, selected]
    exact cursor.currentSite_valid valid bound site

noncomputable def Closure.advance {source : Source} {index : Nat}
    (closure : Closure source index) (valid : source.Valid) (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (closure.cursor.callData valid bound).menu)) : Closure source (index + 1) :=
  let level := source.levelRecord index
  let formed := valid.levels index level (source.levelRecord_lookup index bound)
  let menu := (closure.cursor.callData valid bound).menu
  ⟨closure.cursor.advance valid bound site,
    cast (congrArg LawfulPackets (source.contextAt_succ index level
      (source.levelRecord_lookup index bound)).symm)
      (Nested.extendAt (level.declaration.originFormed formed.declaration)
        (level.actualFormed formed menu) closure.snapshot site)⟩


theorem siteWord_transport {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site first) :
    siteWord (cast (congrArg Scheduled.Site same) site) = siteWord site := by
  cases same
  rfl

theorem evalSite_transport {ctx : Context} {family : Family} {origin : Expr}
    {first second : Scheduled.Code} (same : first = second)
    (original : Scheduled.Formed ctx family origin first)
    (changed : Scheduled.Formed ctx family origin second) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (site : Scheduled.Site first) :
    Scheduled.evalSite original env point site =
      Scheduled.evalSite changed env point (cast (congrArg Scheduled.Site same) site) := by
  cases same
  exact Scheduled.evalSite_coherent original changed env point site

theorem Shape.slot_eq_of_parse {terms : List Term} (shape : Shape terms.length)
    (site : Scheduled.Site (shape.code terms)) (slot : Fin terms.length)
    (parsed : shape.parse (siteWord site) = some slot) : shape.slot site = slot := by
  rw [shape.parse_slot site] at parsed
  exact Option.some.inj parsed

private theorem shape_child_code {terms : List Term} (children : List (Nat × Shape terms.length))
    (index : Fin (children.map fun child => (child.1, child.2.code terms)).length) :
    ((children.map fun child => (child.1, child.2.code terms)).get index).2 =
      (children.get ⟨index.val, by simpa using index.isLt⟩).2.code terms := by
  simp [List.get_eq_getElem]

/-- A successful complete shape word denotes an actual site at the selected slot. -/
theorem Shape.exists_site_of_parse {terms : List Term} (shape : Shape terms.length)
    (word : List SiteTag) (slot : Fin terms.length)
    (parsed : shape.parse word = some slot) :
    ∃ site : Scheduled.Site (shape.code terms), siteWord site = word ∧ shape.slot site = slot := by
  suffices realized : ∃ site : Scheduled.Site (shape.code terms), siteWord site = word by
    obtain ⟨site, words⟩ := realized
    refine ⟨site, words, shape.slot_eq_of_parse site slot ?_⟩
    simpa only [words] using parsed
  induction word generalizing shape with
  | nil => cases shape <;> simp [Shape.parse] at parsed
  | cons tag tail ih =>
      cases shape with
      | empty => simp [Shape.parse] at parsed
      | emit release selected =>
          cases tag <;> cases tail <;> simp [Shape.parse] at parsed
          have same : Shape.code terms (.emit release selected) =
              .emit release (terms.get selected).expression := by rw [Shape.code]
          refine ⟨cast (congrArg Scheduled.Site same.symm) .emit, ?_⟩
          exact siteWord_transport same.symm .emit
      | choice first second =>
          cases tag with
          | left =>
              obtain ⟨inner, words⟩ := ih first (by simpa only [Shape.parse] using parsed)
              have same : Shape.code terms (.choice first second) =
                  .choice (first.code terms) (second.code terms) := by rw [Shape.code]
              refine ⟨cast (congrArg Scheduled.Site same.symm) (.left inner), ?_⟩
              rw [siteWord_transport same.symm (.left inner)]
              exact congrArg (List.cons .left) words
          | right =>
              obtain ⟨inner, words⟩ := ih second (by simpa only [Shape.parse] using parsed)
              have same : Shape.code terms (.choice first second) =
                  .choice (first.code terms) (second.code terms) := by rw [Shape.code]
              refine ⟨cast (congrArg Scheduled.Site same.symm) (.right inner), ?_⟩
              rw [siteWord_transport same.symm (.right inner)]
              exact congrArg (List.cons .right) words
          | gate | capture _ | emit => simp [Shape.parse] at parsed
      | gate release child =>
          cases tag with
          | gate =>
              obtain ⟨inner, words⟩ := ih child (by simpa only [Shape.parse] using parsed)
              have same : Shape.code terms (.gate release child) =
                  .gate release (child.code terms) := by rw [Shape.code]
              refine ⟨cast (congrArg Scheduled.Site same.symm) (.gate inner), ?_⟩
              rw [siteWord_transport same.symm (.gate inner)]
              exact congrArg (List.cons .gate) words
          | left | right | capture _ | emit => simp [Shape.parse] at parsed
      | captured children =>
          cases tag with
          | capture index =>
              simp only [Shape.parse] at parsed
              cases lookup : children[index]? with
              | none => simp [lookup] at parsed
              | some child =>
                  rw [lookup] at parsed
                  obtain ⟨inner, words⟩ := ih child.2 parsed
                  obtain ⟨bound, childAt⟩ := List.getElem?_eq_some_iff.mp lookup
                  let target : Fin (children.map fun child => (child.1, child.2.code terms)).length :=
                    ⟨index, by simpa using bound⟩
                  have innerCode :
                      ((children.map fun child => (child.1, child.2.code terms)).get target).2 =
                        child.2.code terms := by
                    simp [List.get_eq_getElem, target, childAt]
                  let retained := cast (congrArg Scheduled.Site innerCode.symm) inner
                  have retainedWords : siteWord retained = tail :=
                    (siteWord_transport innerCode.symm inner).trans words
                  have same : Shape.code terms (.captured children) =
                      .joinCaptured (children.map fun child => (child.1, child.2.code terms)) := by
                    rw [Shape.code]
                  refine ⟨cast (congrArg Scheduled.Site same.symm) (.captured target retained), ?_⟩
                  rw [siteWord_transport same.symm (.captured target retained)]
                  exact congrArg (List.cons (.capture index)) retainedWords
          | left | right | gate | emit => simp [Shape.parse] at parsed

/-- Shape parsing consumes precisely the complete constructor word of its witness. -/
theorem Shape.parseSite_of_parse {terms : List Term} (shape : Shape terms.length)
    (word : List SiteTag) (slot : Fin terms.length)
    (parsed : shape.parse word = some slot) :
    ∃ site : Scheduled.Site (shape.code terms),
      parseSite (shape.code terms) word = some (site, []) ∧ shape.slot site = slot := by
  obtain ⟨site, words, selected⟩ := shape.exists_site_of_parse word slot parsed
  refine ⟨site, ?_, selected⟩
  rw [← words]
  simpa only [List.append_nil] using parseSite_word site []

theorem Shape.evalSite_slot {ctx : Context} {declaration : Decl} {terms : List Term}
    (typed : ∀ term ∈ terms, term.Valid ctx declaration)
    (shape : Shape terms.length) {carrier : Type} (env : BareEnv ctx carrier) (point : carrier)
    (site : Scheduled.Site (shape.code terms)) :
    Scheduled.evalSite (shape.formed typed) env point site =
      evalOperation ((terms.get (shape.slot site)).formed
        (typed _ (List.get_mem _ _))) env point := by
  cases shape with
  | empty =>
      have same : Shape.code terms .empty = .empty := by rw [Shape.code]
      have absent := cast (congrArg Scheduled.Site same) site
      cases absent
  | emit release slot =>
      have same : Shape.code terms (.emit release slot) =
          .emit release (terms.get slot).expression := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      let formed := Scheduled.Formed.emit (release := release) ((terms.get slot).formed (typed _ (List.get_mem _ _)))
      have words : siteWord actual = siteWord site := siteWord_transport same site
      have compare := evalSite_transport same ((Shape.emit release slot).formed typed) formed env point site
      change Scheduled.evalSite ((Shape.emit release slot).formed typed) env point site = _
      rw [compare]
      change Scheduled.evalSite formed env point actual = _
      cases chosen : actual
      rw [chosen] at words
      have selected : (Shape.emit release slot).slot site = slot := by
        apply Shape.slot_eq_of_parse
        rw [← words]
        simp [siteWord, Shape.parse]
      rw [selected]
      rfl
  | choice first second =>
      have same : Shape.code terms (.choice first second) =
          .choice (first.code terms) (second.code terms) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      let formed := Scheduled.Formed.choice (first.formed typed) (second.formed typed)
      have words : siteWord actual = siteWord site := siteWord_transport same site
      rw [evalSite_transport same ((first.choice second).formed typed) formed env point site]
      change Scheduled.evalSite formed env point actual = _
      cases chosen : actual with
      | left inner =>
          rw [chosen] at words
          have selected : (first.choice second).slot site = first.slot inner := by
            apply Shape.slot_eq_of_parse
            rw [← words]
            simpa only [siteWord, Shape.parse] using first.parse_slot inner
          rw [selected]
          exact first.evalSite_slot typed env point inner
      | right inner =>
          rw [chosen] at words
          have selected : (first.choice second).slot site = second.slot inner := by
            apply Shape.slot_eq_of_parse
            rw [← words]
            simpa only [siteWord, Shape.parse] using second.parse_slot inner
          rw [selected]
          exact second.evalSite_slot typed env point inner
  | gate release child =>
      have same : Shape.code terms (.gate release child) =
          .gate release (child.code terms) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      let formed := Scheduled.Formed.gate (release := release) (child.formed typed)
      have words : siteWord actual = siteWord site := siteWord_transport same site
      rw [evalSite_transport same ((Shape.gate release child).formed typed) formed env point site]
      change Scheduled.evalSite formed env point actual = _
      cases chosen : actual with
      | gate inner =>
          rw [chosen] at words
          have selected : (Shape.gate release child).slot site = child.slot inner := by
            apply Shape.slot_eq_of_parse
            rw [← words]
            simpa only [siteWord, Shape.parse] using child.parse_slot inner
          rw [selected]
          exact child.evalSite_slot typed env point inner
  | captured children =>
      have same : Shape.code terms (.captured children) =
          .joinCaptured (children.map fun child => (child.1, child.2.code terms)) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      let formed := cast (congrArg (Scheduled.Formed ctx declaration.family declaration.origin) same)
        ((Shape.captured children).formed typed)
      have words : siteWord actual = siteWord site := siteWord_transport same site
      rw [evalSite_transport same ((Shape.captured children).formed typed) formed env point site]
      change Scheduled.evalSite formed env point actual = _
      cases formed with
      | joinCaptured childFormed =>
          cases chosen : actual with
          | captured index inner =>
              rw [chosen] at words
              let original : Fin children.length := ⟨index.val, by simpa using index.isLt⟩
              let retained := cast (congrArg Scheduled.Site (shape_child_code children index)) inner
              have innerWords : siteWord retained = siteWord inner :=
                siteWord_transport (shape_child_code children index) inner
              have lookup : children[index.val]? = some (children.get original) := by simp [original]
              have selected : (Shape.captured children).slot site = (children.get original).2.slot retained := by
                apply Shape.slot_eq_of_parse
                rw [← words]
                simp only [siteWord, Shape.parse, lookup]
                rw [← innerWords]
                exact (children.get original).2.parse_slot retained
              rw [selected]
              exact (evalSite_transport (shape_child_code children index)
                (childFormed _ (List.get_mem _ index)) ((children.get original).2.formed typed)
                env point inner).trans ((children.get original).2.evalSite_slot typed env point retained)
termination_by sizeOf shape
decreasing_by
  all_goals subst shape
  all_goals simp_wf
  all_goals first
    | omega
    | have outer := List.sizeOf_lt_of_mem (List.get_mem children original)
      have inner : sizeOf (children.get original).2 < sizeOf (children.get original) := by
        cases children.get original
        simp
      simp only [List.get_eq_getElem, original] at outer inner
      omega

theorem Shape.slot_origin {ctx : Context} {declaration : Decl} {terms : List Term}
    (typed : ∀ term ∈ terms, term.Valid ctx declaration) (shape : Shape terms.length)
    (annotation : Has ctx declaration.origin (.read declaration.family.domain))
    (snapshot : LawfulPackets ctx) (site : Scheduled.Site (shape.code terms)) :
    (evalOperation ((terms.get (shape.slot site)).formed (typed _ (List.get_mem _ _))) snapshot.env ()).1 =
      cast (domain_interpret declaration.family) (snapshot.eval annotation) := by
  rw [← shape.evalSite_slot typed snapshot.env () site]
  exact Scheduled.evalSite_origin _ annotation snapshot.env snapshot.env_laws () site

theorem Shape.extendAt_slot {ctx : Context} {declaration : Decl} {terms : List Term}
    (typed : ∀ term ∈ terms, term.Valid ctx declaration) (shape : Shape terms.length)
    (annotation : Has ctx declaration.origin (.read declaration.family.domain))
    (snapshot : LawfulPackets ctx) (site : Scheduled.Site (shape.code terms)) :
    Nested.extendAt annotation (shape.formed typed) snapshot site =
      snapshot.snoc annotation
        (evalOperation ((terms.get (shape.slot site)).formed (typed _ (List.get_mem _ _))) snapshot.env ())
        (shape.slot_origin typed annotation snapshot site) := by
  let old : {packet : Packet declaration.family //
      packet.1 = cast (domain_interpret declaration.family) (snapshot.eval annotation)} :=
    ⟨Nested.whole annotation snapshot (Nested.childAt annotation (shape.formed typed) snapshot site), rfl⟩
  let fresh : {packet : Packet declaration.family //
      packet.1 = cast (domain_interpret declaration.family) (snapshot.eval annotation)} :=
    ⟨evalOperation ((terms.get (shape.slot site)).formed (typed _ (List.get_mem _ _))) snapshot.env (),
      shape.slot_origin typed annotation snapshot site⟩
  have same : old = fresh := Subtype.ext
    ((Nested.whole_childAt annotation (shape.formed typed) snapshot site).trans
      (shape.evalSite_slot typed snapshot.env () site))
  exact congrArg (fun chosen => snapshot.snoc annotation chosen.val chosen.property) same


theorem Level.unfold_stable {ctx : Context} (level : Level) (valid : level.Valid ctx)
    (fuel extra index : Nat) (enough : index < fuel) :
    level.unfold fuel index = level.unfold (fuel + extra) index := by
  induction fuel generalizing index with
  | zero => omega
  | succ fuel ih =>
      have shifted : fuel + 1 + extra = (fuel + extra) + 1 := by omega
      rw [shifted]
      cases lookup : level.nodes[index]? with
      | none => simp [Level.unfold, lookup]
      | some node =>
          have formed := valid.nodes index node lookup
          cases node with
          | empty => simp [Level.unfold, lookup]
          | emit release slot => simp [Level.unfold, lookup]
          | choice first second =>
              rcases formed with ⟨left, right⟩
              simp only [Level.unfold, lookup]
              rw [ih first (by omega), ih second (by omega)]
          | gate release child =>
              change child < index at formed
              simp only [Level.unfold, lookup]
              rw [ih child (by omega)]
          | captured entries =>
              simp only [Level.unfold, lookup]
              congr 1
              apply List.map_congr_left
              intro entry member
              obtain ⟨capture, retained, child⟩ := formed entry member
              simp only [retained]
              rw [ih capture.child (by omega)]


end Minerva.Affect.DependentCode.SharedSource

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.unfold_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.unfold_stable


/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.siteWord_transport' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.siteWord_transport

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evalSite_transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evalSite_transport

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.slot_eq_of_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.slot_eq_of_parse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.exists_site_of_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.exists_site_of_parse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.parseSite_of_parse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.parseSite_of_parse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.evalSite_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.evalSite_slot

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.slot_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.slot_origin

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.extendAt_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.extendAt_slot


/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseSite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseSite

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseSite_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseSite_word

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseSite_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseSite_sound

/-- info: 'Minerva.Affect.DependentCode.SharedSource.siteWord_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.siteWord_injective

/-- info: 'Minerva.Affect.DependentCode.SharedSource.siteWord_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.siteWord_nonempty

/-- info: 'Minerva.Affect.DependentCode.SharedSource.tokenWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.tokenWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseToken

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseToken_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseToken_word

/-- info: 'Minerva.Affect.DependentCode.SharedSource.parseToken_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.parseToken_sound

/-- info: 'Minerva.Affect.DependentCode.SharedSource.tokenWord_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.tokenWord_injective

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Tag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Tag

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Address' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Address

/-- info: 'Minerva.Affect.DependentCode.SharedSource.packWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.packWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.unpackWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.unpackWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.unpack_packWord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.unpack_packWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.unpackWord_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.unpackWord_sound

/-- info: 'Minerva.Affect.DependentCode.SharedSource.encodeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.encodeCut

/-- info: 'Minerva.Affect.DependentCode.SharedSource.decodeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.decodeCut

/-- info: 'Minerva.Affect.DependentCode.SharedSource.decode_encodeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.decode_encodeCut

/-- info: 'Minerva.Affect.DependentCode.SharedSource.encode_decodeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.encode_decodeCut

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociateSupplied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociateSupplied

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociateTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociateTransport

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociate_cut_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociate_cut_final

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociate_cut_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociate_cut_naturality

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociate_cut_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociate_cut_query

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.reassociated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.reassociated

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.headTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.headTransport

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.codeFrom_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.codeFrom_depth

/-- info: 'Minerva.Affect.DependentCode.SharedSource.restrictCut_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.restrictCut_word

/-- info: 'Minerva.Affect.DependentCode.SharedSource.decodeCut_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.decodeCut_scope

/-- info: 'Minerva.Affect.DependentCode.SharedSource.fullCutEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.fullCutEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.fullCutEquiv_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.fullCutEquiv_word

/-- info: 'Minerva.Affect.DependentCode.SharedSource.fullCutEquiv_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.fullCutEquiv_cut

/-- info: 'Minerva.Affect.DependentCode.SharedSource.restrictCut_stable_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.restrictCut_stable_word

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.advance_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.advance_history

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.advance_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.advance_plan

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.currentSite_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.currentSite_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.HistoryValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.HistoryValid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.initial_historyValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.initial_historyValid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.advance_historyValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.advance_historyValid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Closure.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Closure.advance

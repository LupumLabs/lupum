import Minerva.Affect.DependentCode.NestedSuppliedOccurrences

/-! Transport retains every supplied cut, including prefixes with no complete
descendant. Restriction records incidence before observing whole packet values. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

def Supplied.restrictCut {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    (m n : Nat) → m ≤ n → (supplied.take n).Token → (supplied.take m).Token :=
  match supplied with
  | .done _ => fun _ _ _ _ => ()
  | .call _ _ _ _ _ _ next => by
      intro m n bounded token
      cases m with
      | zero => exact ()
      | succ m =>
          cases n with
          | zero => simp at bounded
          | succ n =>
              exact ⟨token.1, (next token.1).restrictCut m n (Nat.le_of_succ_le_succ bounded) token.2⟩

theorem Supplied.restrictCut_id {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (depth : Nat)
    (token : (supplied.take depth).Token) : supplied.restrictCut depth depth le_rfl token = token := by
  induction supplied generalizing depth with
  | done => cases token; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => cases token; rfl
      | succ depth => exact Sigma.ext rfl (heq_of_eq (ih token.1 depth token.2))

theorem Supplied.restrictCut_comp {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (l m n : Nat) (first : l ≤ m) (second : m ≤ n) (token : (supplied.take n).Token) :
    supplied.restrictCut l m first (supplied.restrictCut m n second token) =
      supplied.restrictCut l n (first.trans second) token := by
  induction supplied generalizing l m n with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases l with
      | zero => rfl
      | succ l =>
          cases m with
          | zero => simp at first
          | succ m =>
              cases n with
              | zero => simp at second
              | succ n =>
                  exact Sigma.ext rfl (heq_of_eq (ih token.1 l m n
                    (Nat.le_of_succ_le_succ first) (Nat.le_of_succ_le_succ second) token.2))

theorem Supplied.restrictCut_cut {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (m n : Nat) (bounded : m ≤ n) (token : supplied.Token) :
    supplied.restrictCut m n bounded (supplied.cut n token) = supplied.cut m token := by
  induction supplied generalizing m n with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases m with
      | zero => rfl
      | succ m =>
          cases n with
          | zero => simp at bounded
          | succ n =>
              exact Sigma.ext rfl (heq_of_eq (ih token.1 m n (Nat.le_of_succ_le_succ bounded) token.2))

theorem Supplied.restrictCut_injective {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (m n : Nat) (bounded : m ≤ n) (full : code.depth ≤ m) :
    Function.Injective (supplied.restrictCut m n bounded) := by
  induction supplied generalizing m n with
  | done => intro first second _; cases first; cases second; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases m with
      | zero => simp [Code.depth] at full
      | succ m =>
          cases n with
          | zero => simp at bounded
          | succ n =>
              rintro ⟨first, firstTail⟩ ⟨second, secondTail⟩ same
              have parents : first = second := congrArg Sigma.fst same
              cases parents
              have tails := (ih first m n (Nat.le_of_succ_le_succ bounded)
                (Nat.le_of_succ_le_succ full)) (eq_of_heq (Sigma.mk.inj same).2)
              exact congrArg (fun tail => (⟨first, tail⟩ :
                (site : Scheduled.Site actual.raw) × ((next site).take n).Token)) tails

def Supplied.finishEquiv {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    (supplied.take code.depth).Token ≃ supplied.Token :=
  match supplied with
  | .done _ => Equiv.refl _
  | .call _ _ _ _ _ _ next => Equiv.sigmaCongrRight (fun site => (next site).finishEquiv)

theorem Supplied.finishEquiv_symm_apply {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token) :
    supplied.finishEquiv.symm token = supplied.cut code.depth token := by
  induction supplied with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      exact Sigma.ext rfl (heq_of_eq (ih token.1 token.2))

theorem Supplied.finishEquiv_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    Bank.map supplied.finishEquiv (supplied.take code.depth).bank = supplied.bank := by
  induction supplied with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      have transported := Bank.bindSigma_naturality (Equiv.refl (Scheduled.Site actual.raw))
        (fun site token => (next site).finishEquiv token) (siteBank actual.raw)
        (fun site => ((next site).take _).bank) (fun site => (next site).bank) ih
      rw [show Bank.map (Equiv.refl (Scheduled.Site actual.raw)) (siteBank actual.raw) =
        siteBank actual.raw from Bank.map_id _] at transported
      exact transported

theorem Supplied.finishEquiv_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : (supplied.take code.depth).Token) :
    HEq ((supplied.take code.depth).final token) (supplied.final (supplied.finishEquiv token)) := by
  induction supplied with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih => exact ih token.1 token.2

namespace Supplied

def castToken {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first) :
    supplied.Token ≃ (cast (congrArg (Supplied formed) same) supplied).Token := by
  cases same
  exact Equiv.refl _

theorem cast_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first) :
    Bank.map (castToken same supplied).symm
      (cast (congrArg (Supplied formed) same) supplied).bank = supplied.bank := by
  cases same
  exact Bank.map_id _

theorem cast_release {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (token : (cast (congrArg (Supplied formed) same) supplied).Token) :
    (cast (congrArg (Supplied formed) same) supplied).release token =
      supplied.release ((castToken same supplied).symm token) := by cases same; rfl

theorem cast_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (token : (cast (congrArg (Supplied formed) same) supplied).Token) :
    (cast (congrArg (Supplied formed) same) supplied).final token =
      supplied.final ((castToken same supplied).symm token) := by cases same; rfl

theorem cast_prefix {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (token : (cast (congrArg (Supplied formed) same) supplied).Token) (depth : Nat) :
    (cast (congrArg (Supplied formed) same) supplied).prefixSnapshot token depth =
      supplied.prefixSnapshot ((castToken same supplied).symm token) depth := by cases same; rfl

def castCutToken {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (depth : Nat) :
    (supplied.take depth).Token ≃
      ((cast (congrArg (Supplied formed) same) supplied).take depth).Token := by
  cases same
  exact Equiv.refl _

theorem cast_cut {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (token : (cast (congrArg (Supplied formed) same) supplied).Token) (depth : Nat) :
    (castCutToken same supplied depth).symm
        ((cast (congrArg (Supplied formed) same) supplied).cut depth token) =
      supplied.cut depth ((castToken same supplied).symm token) := by cases same; rfl

theorem cast_cut_release {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (depth : Nat) (token : ((cast (congrArg (Supplied formed) same) supplied).take depth).Token) :
    ((cast (congrArg (Supplied formed) same) supplied).take depth).release token =
      (supplied.take depth).release ((castCutToken same supplied depth).symm token) := by cases same; rfl

theorem cast_cut_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (depth : Nat) :
    Bank.map (castCutToken same supplied depth).symm
      ((cast (congrArg (Supplied formed) same) supplied).take depth).bank = (supplied.take depth).bank := by
  cases same
  exact Bank.map_id _

theorem cast_cut_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (depth : Nat) (token : ((cast (congrArg (Supplied formed) same) supplied).take depth).Token) :
    ((cast (congrArg (Supplied formed) same) supplied).take depth).final token =
      (supplied.take depth).final ((castCutToken same supplied depth).symm token) := by cases same; rfl

theorem cast_restrict {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (m n : Nat) (bounded : m ≤ n)
    (token : ((cast (congrArg (Supplied formed) same) supplied).take n).Token) :
    (castCutToken same supplied m).symm
        ((cast (congrArg (Supplied formed) same) supplied).restrictCut m n bounded token) =
      supplied.restrictCut m n bounded ((castCutToken same supplied n).symm token) := by cases same; rfl

end Supplied

section Head

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}

def Supplied.headCutView (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat) :
    (supplied.take (depth + 1)).Token ≃
      ((site : Scheduled.Site supplied.source.raw) × ((supplied.next site).take depth).Token) := by
  cases supplied
  exact Equiv.refl _

private theorem headCut_cut (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) (depth : Nat) :
    supplied.headCutView depth (supplied.cut (depth + 1) token) =
      ⟨(supplied.headEquiv token).1, (supplied.next (supplied.headEquiv token).1).cut depth
        (supplied.headEquiv token).2⟩ := by cases supplied; rfl

private theorem headCut_bank (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat) :
    Bank.map (supplied.headCutView depth) (supplied.take (depth + 1)).bank =
      Bank.bindSigma (siteBank supplied.source.raw) (fun site => ((supplied.next site).take depth).bank) := by
  cases supplied
  exact Bank.map_id _

private theorem headCut_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.take (depth + 1)).Token) :
    (supplied.take (depth + 1)).final token =
      ((supplied.next (supplied.headCutView depth token).1).take depth).final
        (supplied.headCutView depth token).2 := by cases supplied; rfl

private theorem headCut_restrict (supplied : Supplied (.call annotation prescribed body) snapshot)
    (m n : Nat) (bounded : m + 1 ≤ n + 1) (token : (supplied.take (n + 1)).Token) :
    supplied.headCutView m (supplied.restrictCut (m + 1) (n + 1) bounded token) =
      ⟨(supplied.headCutView n token).1,
        (supplied.next (supplied.headCutView n token).1).restrictCut m n
          (Nat.le_of_succ_le_succ bounded) (supplied.headCutView n token).2⟩ := by cases supplied; rfl

end Head

structure Supplied.Transport {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (left right : Supplied formed snapshot) where
  cutEquiv : ∀ depth, (left.take depth).Token ≃ (right.take depth).Token
  cut_bank : ∀ depth, Bank.map (cutEquiv depth) (left.take depth).bank = (right.take depth).bank
  cut_final : ∀ depth token, (right.take depth).final (cutEquiv depth token) = (left.take depth).final token
  naturality : ∀ {m n} (bounded : m ≤ n) token,
    right.restrictCut m n bounded (cutEquiv n token) = cutEquiv m (left.restrictCut m n bounded token)

private theorem inverse_bank {α β : Type} (equivalence : α ≃ β) (left : Bank α) (right : Bank β)
    (same : Bank.map equivalence left = right) : Bank.map equivalence.symm right = left := by
  rw [← same, Bank.map_map]
  have inverse : equivalence.symm ∘ equivalence = id := funext equivalence.symm_apply_apply
  rw [inverse, Bank.map_id]

private theorem release_of_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (left right : Supplied formed snapshot)
    (equivalence : left.Token ≃ right.Token) (same : Bank.map equivalence left.bank = right.bank)
    (token : left.Token) : right.release (equivalence token) = left.release token := by
  have query endpoint : (left.bank.query endpoint).map equivalence = right.bank.query endpoint := by
    rw [← Bank.query_map, same]
  have active endpoint : right.release (equivalence token) ≤ endpoint ↔ left.release token ≤ endpoint := by
    rw [← right.mem_query_iff, ← left.mem_query_iff, ← query]
    constructor
    · intro member
      obtain ⟨original, retained, equal⟩ := List.mem_map.mp member
      exact equivalence.injective equal ▸ retained
    · intro member
      exact List.mem_map.mpr ⟨token, member, rfl⟩
  exact Nat.le_antisymm ((active _).mpr le_rfl) ((active _).mp le_rfl)

namespace Supplied.Transport

variable {ctx : Context} {code : Code} {formed : Formed ctx code} {snapshot : LawfulPackets ctx}
  {left right : Supplied formed snapshot}

def refl (supplied : Supplied formed snapshot) : supplied.Transport supplied where
  cutEquiv _ := Equiv.refl _
  cut_bank _ := Bank.map_id _
  cut_final _ _ := rfl
  naturality _ _ := rfl

/-- Compose through the exact middle witness at every cut. -/
def trans {middle : Supplied formed snapshot} (first : left.Transport middle)
    (second : middle.Transport right) : left.Transport right where
  cutEquiv depth := (first.cutEquiv depth).trans (second.cutEquiv depth)
  cut_bank depth := by
    change Bank.map (second.cutEquiv depth ∘ first.cutEquiv depth) _ = _
    rw [← Bank.map_map, first.cut_bank, second.cut_bank]
  cut_final depth token := (second.cut_final depth _).trans (first.cut_final depth token)
  naturality bounded token := by
    change right.restrictCut _ _ bounded (second.cutEquiv _ (first.cutEquiv _ token)) =
      second.cutEquiv _ (first.cutEquiv _ (left.restrictCut _ _ bounded token))
    rw [second.naturality, first.naturality]

theorem trans_cutEquiv {middle : Supplied formed snapshot} (first : left.Transport middle)
    (second : middle.Transport right) (depth : Nat) :
    (first.trans second).cutEquiv depth = (first.cutEquiv depth).trans (second.cutEquiv depth) := rfl

theorem refl_trans_cutEquiv (transport : left.Transport right) (depth : Nat) :
    ((refl left).trans transport).cutEquiv depth = transport.cutEquiv depth :=
  Equiv.refl_trans _

theorem trans_refl_cutEquiv (transport : left.Transport right) (depth : Nat) :
    (transport.trans (refl right)).cutEquiv depth = transport.cutEquiv depth :=
  Equiv.trans_refl _

theorem trans_assoc_cutEquiv {middle last : Supplied formed snapshot}
    (first : left.Transport middle) (second : middle.Transport right) (third : right.Transport last)
    (depth : Nat) : ((first.trans second).trans third).cutEquiv depth =
      (first.trans (second.trans third)).cutEquiv depth :=
  Equiv.trans_assoc _ _ _

def tokenEquiv (transport : left.Transport right) : left.Token ≃ right.Token :=
  left.finishEquiv.symm.trans ((transport.cutEquiv code.depth).trans right.finishEquiv)

theorem refl_tokenEquiv (supplied : Supplied formed snapshot) :
    (refl supplied).tokenEquiv = Equiv.refl supplied.Token := by
  apply Equiv.ext
  intro token
  exact supplied.finishEquiv.apply_symm_apply token

theorem trans_tokenEquiv {middle : Supplied formed snapshot} (first : left.Transport middle)
    (second : middle.Transport right) :
    (first.trans second).tokenEquiv = first.tokenEquiv.trans second.tokenEquiv := by
  apply Equiv.ext
  intro token
  simp only [tokenEquiv, trans, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem refl_trans_tokenEquiv (transport : left.Transport right) :
    ((refl left).trans transport).tokenEquiv = transport.tokenEquiv := by
  rw [trans_tokenEquiv, refl_tokenEquiv, Equiv.refl_trans]

theorem trans_refl_tokenEquiv (transport : left.Transport right) :
    (transport.trans (refl right)).tokenEquiv = transport.tokenEquiv := by
  rw [trans_tokenEquiv, refl_tokenEquiv, Equiv.trans_refl]

theorem trans_assoc_tokenEquiv {middle last : Supplied formed snapshot}
    (first : left.Transport middle) (second : middle.Transport right) (third : right.Transport last) :
    ((first.trans second).trans third).tokenEquiv = (first.trans (second.trans third)).tokenEquiv := by
  rw [trans_tokenEquiv, trans_tokenEquiv, trans_tokenEquiv, trans_tokenEquiv, Equiv.trans_assoc]

theorem bank (transport : left.Transport right) : Bank.map transport.tokenEquiv left.bank = right.bank := by
  change Bank.map (right.finishEquiv ∘ transport.cutEquiv code.depth ∘ left.finishEquiv.symm) left.bank = _
  rw [← Bank.map_map, ← Bank.map_map, inverse_bank _ _ _ left.finishEquiv_bank,
    transport.cut_bank, right.finishEquiv_bank]

theorem query (transport : left.Transport right) (endpoint : Nat) :
    (left.bank.query endpoint).map transport.tokenEquiv = right.bank.query endpoint := by
  rw [← Bank.query_map, transport.bank]

theorem release (transport : left.Transport right) (token : left.Token) :
    right.release (transport.tokenEquiv token) = left.release token :=
  release_of_bank left right transport.tokenEquiv transport.bank token

theorem cut_release (transport : left.Transport right) (depth : Nat) (token : (left.take depth).Token) :
    (right.take depth).release (transport.cutEquiv depth token) = (left.take depth).release token :=
  release_of_bank (left.take depth) (right.take depth) (transport.cutEquiv depth) (transport.cut_bank depth) token

theorem final (transport : left.Transport right) (token : left.Token) :
    right.final (transport.tokenEquiv token) = left.final token := by
  have original := left.finishEquiv_final (left.finishEquiv.symm token)
  rw [Equiv.apply_symm_apply] at original
  have changed := right.finishEquiv_final (transport.cutEquiv code.depth (left.finishEquiv.symm token))
  exact eq_of_heq (changed.symm.trans ((heq_of_eq (transport.cut_final _ _)).trans original))

private theorem full_cut (transport : left.Transport right) (token : left.Token) :
    right.cut code.depth (transport.tokenEquiv token) = transport.cutEquiv code.depth (left.cut code.depth token) := by
  rw [← right.finishEquiv_symm_apply]
  simp only [tokenEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, left.finishEquiv_symm_apply]

theorem cut (transport : left.Transport right) (token : left.Token) (depth : Nat) :
    transport.cutEquiv depth (left.cut depth token) = right.cut depth (transport.tokenEquiv token) := by
  by_cases bounded : depth ≤ code.depth
  · have coherent := transport.naturality bounded (left.cut code.depth token)
    rw [← transport.full_cut, right.restrictCut_cut, left.restrictCut_cut] at coherent
    exact coherent.symm
  · have saturated : code.depth ≤ depth := Nat.le_of_not_ge bounded
    apply right.restrictCut_injective code.depth depth saturated le_rfl
    calc
      right.restrictCut code.depth depth saturated (transport.cutEquiv depth (left.cut depth token)) =
          transport.cutEquiv code.depth (left.cut code.depth token) := by
            simpa only [left.restrictCut_cut] using transport.naturality saturated (left.cut depth token)
      _ = right.cut code.depth (transport.tokenEquiv token) := (transport.full_cut token).symm
      _ = right.restrictCut code.depth depth saturated (right.cut depth (transport.tokenEquiv token)) :=
        (right.restrictCut_cut _ _ _ _).symm

theorem «prefix» (transport : left.Transport right) (token : left.Token) (depth : Nat) :
    right.prefixSnapshot (transport.tokenEquiv token) depth = left.prefixSnapshot token depth := by
  calc
    right.prefixSnapshot (transport.tokenEquiv token) depth =
        cast (congrArg LawfulPackets (code.prefix_finalContext ctx depth))
          ((right.take depth).final (right.cut depth (transport.tokenEquiv token))) :=
      (right.prefix_final _ _).symm
    _ = cast (congrArg LawfulPackets (code.prefix_finalContext ctx depth))
          ((left.take depth).final (left.cut depth token)) := by rw [← transport.cut, transport.cut_final]
    _ = left.prefixSnapshot token depth := left.prefix_final _ _

section Call

variable {family : Family} {origin : Expr} {headCode : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin headCode}
  {body : Formed (ctx ++ [⟨family, origin⟩]) continuation}
  (left right : Supplied (.call annotation prescribed body) snapshot)
  (e : Scheduled.Site left.source.raw ≃ Scheduled.Site right.source.raw)
  (head_bank : Bank.map e (siteBank left.source.raw) = siteBank right.source.raw)
  (q : ∀ site, extendAt annotation right.source.formed snapshot (e site) =
    extendAt annotation left.source.formed snapshot site)
  (children : ∀ site, (left.next site).Transport
    (cast (congrArg (Supplied body) (q site)) (right.next (e site))))

private def callCutEquiv : (depth : Nat) → (left.take depth).Token ≃ (right.take depth).Token
  | 0 => by cases left; cases right; exact Equiv.refl _
  | depth + 1 => (left.headCutView depth).trans
      ((Equiv.sigmaCongr e (fun site => ((children site).cutEquiv depth).trans
        (Supplied.castCutToken (q site) (right.next (e site)) depth).symm)).trans
          (right.headCutView depth).symm)

/-- Lift the supplied child transports at every stored head site and every cut. -/
def callCongr : left.Transport right where
  cutEquiv := callCutEquiv left right e head_bank q children
  cut_bank depth := by
    cases depth with
    | zero => cases left; cases right; exact Bank.map_id _
    | succ depth =>
        have each (site : Scheduled.Site left.source.raw) :
            Bank.map (((children site).cutEquiv depth).trans
              (Supplied.castCutToken (q site) (right.next (e site)) depth).symm)
              ((left.next site).take depth).bank = ((right.next (e site)).take depth).bank := by
          change Bank.map ((Supplied.castCutToken (q site) (right.next (e site)) depth).symm ∘
            (children site).cutEquiv depth) _ = _
          rw [← Bank.map_map, (children site).cut_bank, Supplied.cast_cut_bank]
        have compared := Bank.bindSigma_naturality e
          (fun site => ((children site).cutEquiv depth).trans
            (Supplied.castCutToken (q site) (right.next (e site)) depth).symm)
          (siteBank left.source.raw) (fun site => ((left.next site).take depth).bank)
          (fun site => ((right.next site).take depth).bank) each
        rw [head_bank] at compared
        change Bank.map ((right.headCutView depth).symm ∘
          (Equiv.sigmaCongr e (fun site => ((children site).cutEquiv depth).trans
            (Supplied.castCutToken (q site) (right.next (e site)) depth).symm)) ∘
              left.headCutView depth) _ = _
        change Bank.map (Equiv.sigmaCongr (β₂ := fun site => ((right.next site).take depth).Token)
          e (fun site => ((children site).cutEquiv depth).trans
          (Supplied.castCutToken (q site) (right.next (e site)) depth).symm)) _ = _ at compared
        rw [← Bank.map_map, ← Bank.map_map, headCut_bank, compared]
        exact inverse_bank _ _ _ (headCut_bank right depth)
  cut_final depth token := by
    cases depth with
    | zero => cases left; cases right; rfl
    | succ depth =>
        change (right.take (depth + 1)).final ((right.headCutView depth).symm
          ((Equiv.sigmaCongr e (fun site => ((children site).cutEquiv depth).trans
            (Supplied.castCutToken (q site) (right.next (e site)) depth).symm))
              (left.headCutView depth token))) = _
        rw [headCut_final, Equiv.apply_symm_apply, headCut_final]
        exact (Supplied.cast_cut_final _ _ _ _).symm.trans ((children _).cut_final _ _)
  naturality {m n} bounded token := by
    cases m with
    | zero => cases left; cases right; rfl
    | succ m =>
        cases n with
        | zero => simp at bounded
        | succ n =>
            apply (right.headCutView m).injective
            change right.headCutView m (right.restrictCut (m + 1) (n + 1) bounded
              ((right.headCutView n).symm ((Equiv.sigmaCongr e (fun site =>
                ((children site).cutEquiv n).trans
                  (Supplied.castCutToken (q site) (right.next (e site)) n).symm))
                    (left.headCutView n token)))) =
              right.headCutView m ((right.headCutView m).symm
                ((Equiv.sigmaCongr e (fun site => ((children site).cutEquiv m).trans
                  (Supplied.castCutToken (q site) (right.next (e site)) m).symm))
                    (left.headCutView m (left.restrictCut (m + 1) (n + 1) bounded token))))
            rw [headCut_restrict, Equiv.apply_symm_apply, Equiv.apply_symm_apply, headCut_restrict]
            let parts := left.headCutView n token
            have coherent := (children parts.1).naturality (Nat.le_of_succ_le_succ bounded) parts.2
            have casted := Supplied.cast_restrict (q parts.1) (right.next (e parts.1)) m n
              (Nat.le_of_succ_le_succ bounded) ((children parts.1).cutEquiv n parts.2)
            exact congrArg (fun tail => (⟨e parts.1, tail⟩ :
              (site : Scheduled.Site right.source.raw) × ((right.next site).take m).Token))
                (casted.symm.trans (congrArg
                  (Supplied.castCutToken (q parts.1) (right.next (e parts.1)) m).symm coherent))

theorem callCongr_cutEquiv_succ (depth : Nat) (token : (left.take (depth + 1)).Token) :
    right.headCutView depth ((callCongr left right e head_bank q children).cutEquiv (depth + 1) token) =
      ⟨e (left.headCutView depth token).1,
        (Supplied.castCutToken (q (left.headCutView depth token).1)
          (right.next (e (left.headCutView depth token).1)) depth).symm
            ((children (left.headCutView depth token).1).cutEquiv depth (left.headCutView depth token).2)⟩ := by
  change right.headCutView depth ((right.headCutView depth).symm _) = _
  exact Equiv.apply_symm_apply _ _

theorem callCongr_tokenEquiv :
    (callCongr left right e head_bank q children).tokenEquiv = left.headEquiv.trans
      ((Equiv.sigmaCongr e (fun site => (children site).tokenEquiv.trans
        (Supplied.castToken (q site) (right.next (e site))).symm)).trans right.headEquiv.symm) := by
  apply Equiv.ext
  intro token
  apply right.finishEquiv.symm.injective
  rw [Supplied.finishEquiv_symm_apply, Supplied.finishEquiv_symm_apply]
  rw [← (callCongr left right e head_bank q children).cut token _]
  change (callCongr left right e head_bank q children).cutEquiv (continuation.depth + 1)
    (left.cut (continuation.depth + 1) token) = right.cut (continuation.depth + 1) _
  apply (right.headCutView continuation.depth).injective
  rw [callCongr_cutEquiv_succ, headCut_cut, headCut_cut]
  simp only [Equiv.trans_apply]
  rw [(right.headEquiv).apply_symm_apply]
  let parts := left.headEquiv token
  change (⟨e parts.1,
    (Supplied.castCutToken (q parts.1) (right.next (e parts.1)) continuation.depth).symm
      ((children parts.1).cutEquiv continuation.depth ((left.next parts.1).cut continuation.depth parts.2))⟩ :
    (site : Scheduled.Site right.source.raw) × ((right.next site).take continuation.depth).Token) =
      ⟨e parts.1, (right.next (e parts.1)).cut continuation.depth
        ((Supplied.castToken (q parts.1) (right.next (e parts.1))).symm ((children parts.1).tokenEquiv parts.2))⟩
  apply congrArg (fun tail => (⟨e parts.1, tail⟩ :
    (site : Scheduled.Site right.source.raw) × ((right.next site).take continuation.depth).Token))
  rw [(children parts.1).cut, Supplied.cast_cut]

end Call

end Supplied.Transport

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrictCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrictCut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_id

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrictCut_injective

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_symm_apply

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.finishEquiv_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castToken

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCutToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCutToken

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_cut_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cast_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cast_restrict

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.headCutView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.headCutView

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr_cutEquiv_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr_cutEquiv_succ

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.callCongr_tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_trans_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_trans_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_refl_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_refl_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_assoc_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_assoc_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_trans_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.refl_trans_tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_refl_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_refl_tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_assoc_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.trans_assoc_tokenEquiv

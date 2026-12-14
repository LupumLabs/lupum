import Minerva.Affect.DependentCode.InterpretationAgreement

/-! Finite lawful packet snapshots. Coherence certifies pure interpretation;
it supplies no producer occurrence, execution receipt, or resource authority. -/

namespace Minerva.Affect.DependentCode

/-- One retained whole packet for each raw declaration, in declaration order. -/
def PacketData : Context → Type
  | [] => Unit
  | declaration :: ctx => Packet declaration.family × PacketData ctx

/-- Lookup is determined by the finite retained data; only the family is transported. -/
def PacketData.lookup : {ctx : Context} → PacketData ctx →
    (f : Family) → (j : Nat) → (r : Expr) →
    ctx[j]? = some ⟨f, r⟩ → Packet f
  | [], _, _, _, _, lookup => by simp at lookup
  | declaration :: _, packets, f, 0, r, lookup => by
    change some declaration = some ⟨f, r⟩ at lookup
    exact cast (congrArg Packet (congrArg FieldDecl.family (Option.some.inj lookup))) packets.1
  | _ :: ctx, packets, f, j + 1, r, lookup =>
    PacketData.lookup packets.2 f j r (by simpa using lookup)

/-- Append retains every old head and stores the supplied packet at the fresh level. -/
def PacketData.snoc : {ctx : Context} → PacketData ctx →
    (declaration : FieldDecl) → Packet declaration.family →
    PacketData (ctx ++ [declaration])
  | [], _, _, packet => (packet, ())
  | _ :: _, packets, declaration, packet =>
    (packets.1, PacketData.snoc packets.2 declaration packet)

/-- Restriction keeps the first k packets; oversize requests retain the whole list. -/
def PacketData.take : {ctx : Context} → PacketData ctx → (k : Nat) → PacketData (ctx.take k)
  | _, _, 0 => ()
  | [], _, _ + 1 => ()
  | _ :: _, packets, k + 1 => (packets.1, PacketData.take packets.2 k)

/-- The only lookup implementation is the retained packet traversal. -/
def PacketData.env {ctx : Context} (packets : PacketData ctx) (root : Fin 3) :
    BareEnv ctx Unit where
  root _ := root
  packet f j r lookup _ := packets.lookup f j r lookup

private theorem lookup_bound {ctx : Context} {j : Nat} {declaration : FieldDecl}
    (lookup : ctx[j]? = some declaration) : j < ctx.length := by
  induction ctx generalizing j with
  | nil => simp at lookup
  | cons head tail ih =>
    cases j with
    | zero => simp
    | succ j => exact Nat.succ_lt_succ (ih (by simpa using lookup))

private theorem lookup_append_old (ctx suffix : Context) (j : Nat) (bound : j < ctx.length) :
    (ctx ++ suffix)[j]? = ctx[j]? := by
  induction ctx generalizing j with
  | nil => simp at bound
  | cons head tail ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ bound)

private theorem lookup_append_fresh (ctx : Context) (declaration : FieldDecl) :
    (ctx ++ [declaration])[ctx.length]? = some declaration := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact ih

private theorem pair_heq {A B C : Type} (a : A) {b : B} {c : C} (same : HEq b c) :
    HEq (a, b) (a, c) := by
  cases same
  rfl

/-- Full-width restriction recovers the retained data itself. -/
theorem PacketData.take_length {ctx : Context} (packets : PacketData ctx) :
    HEq (packets.take ctx.length) packets := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact pair_heq packets.1 (ih packets.2)

/-- Repeated restriction retains exactly the minimum requested prefix. -/
theorem PacketData.take_take {ctx : Context} (packets : PacketData ctx) (m n : Nat) :
    HEq ((packets.take m).take n) (packets.take (min n m)) := by
  induction ctx generalizing m n with
  | nil =>
    cases m with
    | zero => cases n <;> rfl
    | succ m =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.succ_min_succ]
        rfl
  | cons head tail ih =>
    cases m with
    | zero => cases n <;> rfl
    | succ m =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [Nat.succ_min_succ]
        exact pair_heq packets.1 (ih packets.2 m n)

/-- Taking an old-width prefix after append preserves the original prefix data. -/
theorem PacketData.take_snoc_old {ctx : Context} (packets : PacketData ctx)
    (declaration : FieldDecl) (packet : Packet declaration.family) (k : Nat)
    (bound : k ≤ ctx.length) :
    HEq ((packets.snoc declaration packet).take k) (packets.take k) := by
  induction ctx generalizing k with
  | nil =>
    have zero : k = 0 := by simpa using bound
    subst k
    rfl
  | cons head tail ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact pair_heq packets.1 (ih packets.2 k (by simpa using bound))

/-- Restriction to the preceding width recovers all pre-append packet data. -/
theorem PacketData.take_snoc {ctx : Context} (packets : PacketData ctx)
    (declaration : FieldDecl) (packet : Packet declaration.family) :
    HEq ((packets.snoc declaration packet).take ctx.length) packets :=
  (packets.take_snoc_old declaration packet ctx.length (Nat.le_refl _)).trans packets.take_length

/-- Every available prefix lookup is the exact corresponding lookup in the whole data. -/
theorem PacketData.lookup_take {ctx : Context} (packets : PacketData ctx) (k : Nat)
    {f : Family} {j : Nat} {r : Expr} (lookup : (ctx.take k)[j]? = some ⟨f, r⟩) :
    (packets.take k).lookup f j r lookup =
      packets.lookup f j r (Context.inclusion_take ctx k j ⟨f, r⟩ lookup) := by
  induction ctx generalizing k j with
  | nil => simp at lookup
  | cons head tail ih =>
    cases k with
    | zero => simp at lookup
    | succ k =>
      cases j with
      | zero => rfl
      | succ j => exact ih packets.2 k (by simpa using lookup)

/-- Old levels return the exact retained packet, without reevaluating it. -/
theorem PacketData.lookup_snoc_old {ctx : Context} (packets : PacketData ctx)
    (declaration : FieldDecl) (packet : Packet declaration.family)
    {f : Family} {j : Nat} {r : Expr} (lookup : ctx[j]? = some ⟨f, r⟩) :
    (packets.snoc declaration packet).lookup f j r
      (Context.inclusion_append ctx [declaration] j ⟨f, r⟩ lookup) =
      packets.lookup f j r lookup := by
  induction ctx generalizing j with
  | nil => simp at lookup
  | cons head tail ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih packets.2 (by simpa using lookup)

/-- Any lookup proof for the fresh declaration returns precisely the supplied packet. -/
theorem PacketData.lookup_snoc_fresh {ctx : Context} (packets : PacketData ctx)
    (declaration : FieldDecl) (packet : Packet declaration.family)
    (lookup : (ctx ++ [declaration])[ctx.length]? = some declaration) :
    (packets.snoc declaration packet).lookup declaration.family ctx.length
      declaration.origin lookup = packet := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact ih packets.2 lookup

private theorem PacketData.snoc_laws {ctx : Context} (packets : PacketData ctx)
    (root : Fin 3) (formed : CtxOK ctx) (laws : EnvLaws (packets.env root))
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (evalOperation origin (packets.env root) ())) :
    EnvLaws ((packets.snoc ⟨f, r⟩ packet).env root) := by
  constructor
  intro family level expression lookup typing point
  by_cases old : level < ctx.length
  · have priorLookup : ctx[level]? = some ⟨family, expression⟩ :=
      (lookup_append_old ctx [⟨f, r⟩] level old).symm.trans lookup
    have priorOrigin := formed.originRead priorLookup
    have samePacket :
        (packets.snoc ⟨f, r⟩ packet).lookup family level expression lookup =
          packets.lookup family level expression priorLookup :=
      packets.lookup_snoc_old ⟨f, r⟩ packet priorLookup
    have sameEval := eval_weaken_of_agreement (Context.inclusion_append ctx [⟨f, r⟩])
      priorOrigin (packets.env root) ((packets.snoc ⟨f, r⟩ packet).env root) () point rfl
      (fun family level expression found => packets.lookup_snoc_old ⟨f, r⟩ packet found)
    have arbitraryEval := eval_coherent typing (priorOrigin.weaken_append [⟨f, r⟩])
      ((packets.snoc ⟨f, r⟩ packet).env root) point
    exact (congrArg Sigma.fst samePacket).trans
      ((laws.field_origin family level expression priorLookup priorOrigin ()).trans
        (congrArg (cast (domain_interpret family)) (arbitraryEval.trans sameEval).symm))
  · have fresh : level = ctx.length := by
      have bound := lookup_bound lookup
      simp only [List.length_append, List.length_singleton] at bound
      omega
    subst level
    have same : (⟨f, r⟩ : FieldDecl) = ⟨family, expression⟩ :=
      Option.some.inj ((lookup_append_fresh ctx ⟨f, r⟩).symm.trans lookup)
    have familySame : family = f := (congrArg FieldDecl.family same).symm
    have expressionSame : expression = r := (congrArg FieldDecl.origin same).symm
    subst family
    subst expression
    have samePacket := packets.lookup_snoc_fresh ⟨f, r⟩ packet lookup
    have sameEval := eval_weaken_of_agreement (Context.inclusion_append ctx [⟨f, r⟩])
      origin (packets.env root) ((packets.snoc ⟨f, r⟩ packet).env root) () point rfl
      (fun family level expression found => packets.lookup_snoc_old ⟨f, r⟩ packet found)
    have arbitraryEval := eval_coherent typing (origin.weaken_append [⟨f, r⟩])
      ((packets.snoc ⟨f, r⟩ packet).env root) point
    exact (congrArg Sigma.fst samePacket).trans
      (agrees.trans (congrArg (cast (domain_interpret f)) (arbitraryEval.trans sameEval).symm))

private theorem PacketData.take_laws {ctx : Context} (packets : PacketData ctx)
    (root : Fin 3) (laws : EnvLaws (packets.env root)) (k : Nat) :
    EnvLaws ((packets.take k).env root) := by
  constructor
  intro family level expression lookup typing point
  have inclusion := Context.inclusion_take ctx k
  have samePacket := packets.lookup_take k lookup
  have sameEval := eval_weaken_of_agreement inclusion typing ((packets.take k).env root)
    (packets.env root) point () rfl
    (fun family level expression found => (packets.lookup_take k found).symm)
  exact (congrArg Sigma.fst samePacket).trans
    ((laws.field_origin family level expression (inclusion level ⟨family, expression⟩ lookup)
      (typing.weaken inclusion) ()).trans (congrArg (cast (domain_interpret family)) sameEval))

/-- A formed finite logical snapshot with pure field coherence, not production evidence. -/
structure LawfulPackets (ctx : Context) where
  root : Fin 3
  packets : PacketData ctx
  formed : CtxOK ctx
  coherent : EnvLaws (packets.env root)

def LawfulPackets.env {ctx : Context} (lawful : LawfulPackets ctx) : BareEnv ctx Unit :=
  lawful.packets.env lawful.root

theorem LawfulPackets.env_laws {ctx : Context} (lawful : LawfulPackets ctx) :
    EnvLaws lawful.env := lawful.coherent

def LawfulPackets.lookup {ctx : Context} (lawful : LawfulPackets ctx)
    (f : Family) (j : Nat) (r : Expr) (found : ctx[j]? = some ⟨f, r⟩) : Packet f :=
  lawful.packets.lookup f j r found

def LawfulPackets.eval {ctx : Context} (lawful : LawfulPackets ctx)
    {e : Expr} {sort : JSort} (h : Has ctx e sort) : Range sort :=
  evalOperation h lawful.env ()

/-- The caller fixes the logical root before any declaration is installed. -/
def LawfulPackets.nil (root : Fin 3) : LawfulPackets [] where
  root := root
  packets := ()
  formed := .nil
  coherent := by
    constructor
    intro family level origin lookup typing point
    simp at lookup

/-- Origin agreement is owed at the old prefix; coherence of the new context is derived. -/
def LawfulPackets.snoc {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin)) :
    LawfulPackets (ctx ++ [⟨f, r⟩]) where
  root := lawful.root
  packets := lawful.packets.snoc ⟨f, r⟩ packet
  formed := .append lawful.formed origin
  coherent := lawful.packets.snoc_laws lawful.root lawful.formed lawful.coherent origin packet agrees

/-- A prefix view derives both formation and coherence from the retained whole snapshot. -/
def LawfulPackets.take {ctx : Context} (lawful : LawfulPackets ctx) (k : Nat) :
    LawfulPackets (ctx.take k) where
  root := lawful.root
  packets := lawful.packets.take k
  formed := lawful.formed.take k
  coherent := lawful.packets.take_laws lawful.root lawful.coherent k

@[simp] theorem LawfulPackets.root_nil (root : Fin 3) : (LawfulPackets.nil root).root = root := rfl

@[simp] theorem LawfulPackets.root_snoc {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin)) :
    (lawful.snoc origin packet agrees).root = lawful.root := rfl

@[simp] theorem LawfulPackets.root_take {ctx : Context} (lawful : LawfulPackets ctx) (k : Nat) :
    (lawful.take k).root = lawful.root := rfl

theorem LawfulPackets.packets_take_length {ctx : Context} (lawful : LawfulPackets ctx) :
    HEq (lawful.take ctx.length).packets lawful.packets := lawful.packets.take_length

theorem LawfulPackets.packets_take_take {ctx : Context} (lawful : LawfulPackets ctx) (m n : Nat) :
    HEq ((lawful.take m).take n).packets (lawful.take (min n m)).packets :=
  lawful.packets.take_take m n

theorem LawfulPackets.packets_take_snoc {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin)) :
    HEq ((lawful.snoc origin packet agrees).take ctx.length).packets lawful.packets :=
  lawful.packets.take_snoc ⟨f, r⟩ packet

theorem LawfulPackets.lookup_take {ctx : Context} (lawful : LawfulPackets ctx) (k : Nat)
    {f : Family} {j : Nat} {r : Expr} (found : (ctx.take k)[j]? = some ⟨f, r⟩) :
    (lawful.take k).lookup f j r found =
      lawful.lookup f j r (Context.inclusion_take ctx k j ⟨f, r⟩ found) :=
  lawful.packets.lookup_take k found

theorem LawfulPackets.lookup_snoc_old {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin))
    {oldFamily : Family} {level : Nat} {oldOrigin : Expr}
    (found : ctx[level]? = some ⟨oldFamily, oldOrigin⟩) :
    (lawful.snoc origin packet agrees).lookup oldFamily level oldOrigin
      (Context.inclusion_append ctx [⟨f, r⟩] level ⟨oldFamily, oldOrigin⟩ found) =
      lawful.lookup oldFamily level oldOrigin found :=
  lawful.packets.lookup_snoc_old ⟨f, r⟩ packet found

theorem LawfulPackets.lookup_snoc_fresh {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin))
    (found : (ctx ++ [⟨f, r⟩])[ctx.length]? = some ⟨f, r⟩) :
    (lawful.snoc origin packet agrees).lookup f ctx.length r found = packet :=
  lawful.packets.lookup_snoc_fresh ⟨f, r⟩ packet found

/-- Any earlier expression keeps its entire evaluation after extension. -/
theorem LawfulPackets.eval_snoc {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r : Expr} (origin : Has ctx r (.read f.domain)) (packet : Packet f)
    (agrees : packet.1 = cast (domain_interpret f) (lawful.eval origin))
    {e : Expr} {sort : JSort} (h : Has ctx e sort) :
    (lawful.snoc origin packet agrees).eval (h.weaken_append [⟨f, r⟩]) = lawful.eval h :=
  eval_weaken_of_agreement (Context.inclusion_append ctx [⟨f, r⟩]) h lawful.env
    (lawful.snoc origin packet agrees).env () () rfl
    (fun _ _ _ found => lawful.lookup_snoc_old origin packet agrees found)

/-- Expressions admitted in the retained prefix agree with their weakened whole-context evaluation. -/
theorem LawfulPackets.eval_take {ctx : Context} (lawful : LawfulPackets ctx) (k : Nat)
    {e : Expr} {sort : JSort} (h : Has (ctx.take k) e sort) :
    lawful.eval (h.weaken (Context.inclusion_take ctx k)) = (lawful.take k).eval h :=
  eval_weaken_of_agreement (Context.inclusion_take ctx k) h (lawful.take k).env lawful.env () () rfl
    (fun _ _ _ found => (lawful.lookup_take k found).symm)

/-- Fibre projection reconstructs the exact retained whole packet. -/
theorem LawfulPackets.packet_reconstruct {ctx : Context} (lawful : LawfulPackets ctx)
    {f : Family} {r v : Expr} (h : Has ctx v (.value f r)) :
    (⟨cast (domain_interpret f) (lawful.eval h.originRead),
      valueInFibre h lawful.env lawful.env_laws ()⟩ : Packet f) = lawful.eval h :=
  Minerva.Affect.DependentCode.packet_reconstruct h lawful.env lawful.env_laws ()

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.PacketData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData

/-- info: 'Minerva.Affect.DependentCode.PacketData.lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.lookup

/-- info: 'Minerva.Affect.DependentCode.PacketData.snoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.snoc

/-- info: 'Minerva.Affect.DependentCode.PacketData.take' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.take

/-- info: 'Minerva.Affect.DependentCode.PacketData.env' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.env

/-- info: 'Minerva.Affect.DependentCode.PacketData.take_length' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.take_length

/-- info: 'Minerva.Affect.DependentCode.PacketData.take_take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.take_take

/-- info: 'Minerva.Affect.DependentCode.PacketData.take_snoc_old' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.take_snoc_old

/-- info: 'Minerva.Affect.DependentCode.PacketData.take_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.take_snoc

/-- info: 'Minerva.Affect.DependentCode.PacketData.lookup_take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.lookup_take

/-- info: 'Minerva.Affect.DependentCode.PacketData.lookup_snoc_old' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.lookup_snoc_old

/-- info: 'Minerva.Affect.DependentCode.PacketData.lookup_snoc_fresh' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.PacketData.lookup_snoc_fresh

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.env' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.env

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.env_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.env_laws

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.lookup

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.eval

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.nil

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.snoc

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.take

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.root_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.root_nil

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.root_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.root_snoc

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.root_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.root_take

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.packets_take_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.packets_take_length

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.packets_take_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.packets_take_take

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.packets_take_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.packets_take_snoc

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.lookup_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.lookup_take

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.lookup_snoc_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.lookup_snoc_old

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.lookup_snoc_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.lookup_snoc_fresh

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.eval_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.eval_snoc

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.eval_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.eval_take

/-- info: 'Minerva.Affect.DependentCode.LawfulPackets.packet_reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.LawfulPackets.packet_reconstruct

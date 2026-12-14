import Minerva.Affect.Formation
import MinervaOrder.FutureEvidenceDependentMembership
import Minerva.Verification.ReceiptLetJoin

/-! Signed dependent sequencing for the Issy shared-bounds caller. The producer
supplies one exact site and full first return. The second primitive consumes
the middle owner from that return. Profiles collect possible observations;
their members are reusable evidence and confer no native ownership. -/

namespace Minerva.Verification.Issy.SignedReceiptLet

open Aeneas Aeneas.Std Result issy_lifecycle bounds shared_bounds
open Minerva.Verification.ReceiptLetJoin
open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect
open scoped Classical

variable {frame : List Issuance}

/-- The saved payload's type follows the actual first canonical constructor. -/
structure Suffix (i : CallReceipt frame) where
  saved : Payload i.reply.invocation.canonical
  saved_eq : saved = payload i.reply.invocation.canonical
  second : Reply
  entered : SharedBounds.invoke i.reply.owner (SharedBoundsFollowup.followupRequest i.reply.invocation) = ok second

def Suffix.request {i : CallReceipt frame} (_ : Suffix i) : Request :=
  SharedBoundsFollowup.followupRequest i.reply.invocation

abbrev Answer (frame : List Issuance) := Σ i : CallReceipt frame, Suffix i

/-- The body computes the second primitive on its input witness. Its normal
return is uniquely determined by the generated shared-bounds contract. -/
def continuation (i : CallReceipt frame) : Suffix i :=
  ⟨payload i.reply.invocation.canonical, rfl, _, SharedBoundsGenerated.invoke_complete _ _⟩

theorem continuation_call (i : CallReceipt frame) :
    SharedBounds.invoke i.reply.owner (continuation i).request = ok (continuation i).second ∧
    (continuation i).second.invocation.request = (continuation i).request :=
  ⟨(continuation i).entered, SharedBoundsGenerated.request_retained _ _ _ (continuation i).entered⟩

/-- Every inhabitant retains exactly the native second reply and saved
payload for its index. -/
theorem Suffix.eq_continuation {i : CallReceipt frame} (suffix : Suffix i) : suffix = continuation i := by
  rcases suffix with ⟨saved, retained, second, entered⟩
  subst saved
  have same : second = (continuation i).second := Result.ok.inj (entered.symm.trans (continuation i).entered)
  subst second
  rfl

/-- Both canonical branches enter their second request on the first reply's
owner. The captured equation certifies the exact second reply. -/
def bind (first : Result (CallReceipt frame)) : Result (Answer frame) := do
  let i ← first
  let next ← issue (fun _ : Unit =>
    SharedBounds.invoke i.reply.owner (SharedBoundsFollowup.followupRequest i.reply.invocation)) ()
  ok ⟨i, ⟨payload i.reply.invocation.canonical, rfl, next.reply, next.actual⟩⟩

theorem bind_return (i : CallReceipt frame) : bind (ok i) = ok ⟨i, continuation i⟩ := by
  simp only [bind, bind_tc_ok]
  rw [issue_ok (call := fun _ : Unit =>
    SharedBounds.invoke i.reply.owner (SharedBoundsFollowup.followupRequest i.reply.invocation))
    (site := ()) (continuation i).entered]
  rfl

/-- In this total second primitive, an outer error or divergence can only
come from the producer. A returned canonical refusal reaches the body. -/
theorem bind_outer (first : Result (CallReceipt frame)) :
    (∀ error, bind first = fail error ↔ first = fail error) ∧ (bind first = div ↔ first = div) := by
  cases first with
  | fail error => simp [bind]
  | div => simp [bind]
  | ok i => simp [bind_return]

/-- Erasure restores both original invocation values and the last returned owner. -/
def erase (answer : Answer frame) : TwoReply :=
  ⟨answer.1.reply.invocation, answer.2.second.invocation, answer.2.second.owner⟩

theorem caller_exact (site : CallSite frame) :
    bind (issue CallSite.invoke site) = ok ⟨site.issued, continuation site.issued⟩ ∧
      SharedBounds.invoke_with_followup site.current.val site.request =
        ok (erase ⟨site.issued, continuation site.issued⟩) := by
  constructor
  · rw [site.issue_exact, bind_return]
  · exact SharedBoundsFollowup.followup_complete _ _

/-- Every certified answer erases to the actual return of its own caller. -/
theorem erase_actual (answer : Answer frame) :
    SharedBounds.invoke_with_followup answer.1.site.current.val answer.1.site.request = ok (erase answer) := by
  rcases answer with ⟨⟨site, first, entered⟩, suffix⟩
  have same : first = site.issued.reply := Result.ok.inj (entered.symm.trans site.issued.actual)
  subst first
  rw [suffix.eq_continuation]
  exact (caller_exact site).2

/-- Invert an arbitrary generated two-call return. Its first, middle and
last values agree with the retained site and the certified continuation. -/
theorem actual_path (site : CallSite frame) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup site.current.val site.request = ok returned) :
    let i := site.issued
    SharedBounds.invoke site.current.val site.request = ok ⟨returned.first, i.reply.owner⟩ ∧
      SharedBounds.invoke i.reply.owner (SharedBoundsFollowup.followupRequest returned.first) =
        ok ⟨returned.second, returned.owner⟩ ∧
      returned.second.request = (continuation i).request ∧ erase ⟨i, continuation i⟩ = returned := by
  obtain ⟨first, second, enteredFirst, enteredSecond, _, request, hfirst, hsecond, owner⟩ :=
    SharedBoundsFollowup.followup_actual_threading _ _ returned actual
  have same : first = site.issued.reply := Result.ok.inj (enteredFirst.symm.trans site.issued.actual)
  subst first
  refine ⟨?_, ?_, ?_, Result.ok.inj ((caller_exact site).2.symm.trans actual)⟩
  · rw [hfirst]
    exact site.issued.actual
  · rw [hfirst, hsecond, owner]
    exact enteredSecond
  · rw [hsecond]
    exact request

/-- A constant world diagram retains the complete issuer and receipt at every
semantic time. Time has no operational role in this caller. -/
abbrev Receipts (frame : List Issuance) : Nat ⥤ Type := (Functor.const Nat).obj (CallReceipt frame)

abbrev Lexical (frame : List Issuance) (D : Type) : Formation.Tail (Receipts frame) :=
  .constant ((Functor.const Nat).obj D)

private def resultFamily (frame : List Issuance) : (Receipts frame).Elements ⥤ Type where
  obj x := Suffix x.2
  map f := eqToHom (congrArg Suffix (show _ = _ from f.property))

private def bodySection (frame : List Issuance) : Section (resultFamily frame) where
  app x := ↾fun _ => continuation x.2
  naturality := by
    rintro ⟨w, a⟩ ⟨v, b⟩ h
    have same : a = b := h.property
    subst b
    rfl

abbrev motive (frame : List Issuance) (D : Type) :=
  DependentMembership.family (Lexical frame D).context (resultFamily frame)

/-- The library derives positive transport for a first witness and its
dependent continuation in the negative lexical tail. -/
noncomputable def signedExtension (frame : List Issuance) (D : Type) :
    SectionExtension.ExtensionAt (unitLift (Lexical frame D).context) (FutureEvidence.diagram (motive frame D)) :=
  let F := DependentMembership.free (Lexical frame D).context (resultFamily frame) (Lexical frame D).negative
  ⟨DependentExtension.extend F, unit_law F⟩

noncomputable def signedBody (frame : List Issuance) (D : Type) :=
  DependentMembership.body (Lexical frame D).context (resultFamily frame) (bodySection frame)

/-- Restriction recovers the body that selected and entered the second call. -/
theorem signed_unit (frame : List Issuance) (D : Type) :
    SectionExtension.restrict (unitLift (Lexical frame D).context) (FutureEvidence.diagram (motive frame D))
      ((signedExtension frame D).1 (signedBody frame D)) = signedBody frame D :=
  (signedExtension frame D).2 _

private abbrev Point (frame : List Issuance) (D : Type) := (totalFunctor (Lexical frame D).context).Elements

private def answerAt {D : Type} (x : Point frame D) (result : (motive frame D).obj x) : Answer frame :=
  ⟨result.1.val, result.2⟩

noncomputable def observeFuture {D : Type} {x y : Point frame D} (arrow : x ⟶ y) : Finset (Answer frame) :=
  ((((signedExtension frame D).1 (signedBody frame D)).app x PUnit.unit).app arrow).image (answerAt y)

/-- The selected first witness and its dependent suffix remain paired at every
future observation of an arbitrary input profile. -/
theorem signed_future {D : Type} {x y : Point frame D} (arrow : x ⟶ y) :
    observeFuture arrow =
      (y.2.1.app (𝟙 y.1)).image (fun i => (⟨i, continuation i⟩ : Answer frame)) := by
  change (((DependentMembership.extend (Lexical frame D).context (resultFamily frame) (bodySection frame)
    (Lexical frame D).negative).app x PUnit.unit).app arrow).image (answerAt y) = _
  rw [DependentMembership.extend_future]
  ext answer
  simp only [Finset.mem_image, answerAt, DependentMembership.pack, bodySection]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨i, included, rfl⟩
    exact ⟨_, ⟨⟨i, included⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Form a lexical substitution solely on reusable source data. -/
def reindex {D E : Type} (f : D → E) : Formation.Substitution (Lexical frame D) (Lexical frame E) :=
  .constant { app := fun _ => ↾f, naturality := fun _ _ _ => rfl }

noncomputable def pulledSection {D E : Type} (f : D → E) :=
  let h := (reindex (frame := frame) f).interpret
  let F := DependentMembership.free (Lexical frame E).context (resultFamily frame) (Lexical frame E).negative
  DependentExtension.extend (h.positiveFamily F) (TailSubstitution.body h (signedBody frame E))

/-- This equation compares extension of the transported body with pullback of
the original whole section, for all profiles and every lexical substitution. -/
theorem signed_substitution {D E : Type} (f : D → E) :
    pulledSection (frame := frame) f =
      SectionExtension.restrict (totalNatTrans (reindex f).interpret.map) (FutureEvidence.diagram (motive frame E))
        ((signedExtension frame E).1 (signedBody frame E)) :=
  TailSubstitution.extend_pull (reindex (frame := frame) f).interpret
    (DependentMembership.free (Lexical frame E).context (resultFamily frame) (Lexical frame E).negative) (signedBody frame E)

/-- A singleton input is furnished by the exact first return. -/
def point {D : Type} (time : Nat) (i : CallReceipt frame) (d : D) : Point frame D :=
  ⟨time, ⟨Behavior.pure i, d⟩⟩

theorem reindex_point {D E : Type} (f : D → E) (time : Nat) (i : CallReceipt frame) (d : D) :
    (CategoryOfElements.map (totalNatTrans (reindex f).interpret.map)).obj (point time i d) =
      point time i (f d) := rfl

/-- Observe the transported signed section on the caller selected by this
lexical input. Projection keeps the full first and certified second replies. -/
noncomputable def observe {D E : Type} (f : D → E) (read : E → CallSite frame) (d : D) (time : Nat) :
    Finset (Answer frame) :=
  let i := (read (f d)).issued
  let x := point time i d
  let y := point time i (f d)
  (((pulledSection f).app x PUnit.unit).app (𝟙 y)).image (answerAt y)

/-- At an actual first return, the pulled signed section obtains the singleton
of exactly the answer of the two-call native bind. -/
theorem at_call {D E : Type} (f : D → E) (read : E → CallSite frame) (d : D) (time : Nat) :
    let site := read (f d)
    let i := site.issued
    (bind (issue CallSite.invoke site) = ok ⟨i, continuation i⟩) ∧
      observe f read d time = {⟨i, continuation i⟩} ∧
      SharedBounds.invoke site.current.val site.request = ok i.reply ∧
      SharedBounds.invoke i.reply.owner (continuation i).request = ok (continuation i).second ∧
      SharedBounds.invoke_with_followup site.current.val site.request =
        ok (erase ⟨i, continuation i⟩) := by
  let site := read (f d)
  let i := site.issued
  let y := point time i (f d)
  refine ⟨(caller_exact site).1, ?_, i.actual, (continuation_call i).1, (caller_exact site).2⟩
  unfold observe
  rw [signed_substitution]
  change observeFuture (𝟙 y) = _
  rw [signed_future]
  change ({i} : Finset (CallReceipt frame)).image (fun j => (⟨j, continuation j⟩ : Answer frame)) = _
  simp [i, site]

end Minerva.Verification.Issy.SignedReceiptLet

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Suffix

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Suffix.request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Suffix.request

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Answer

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.continuation

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.continuation_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.continuation_call

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Suffix.eq_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Suffix.eq_continuation

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.bind

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.bind_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.bind_return

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.bind_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.bind_outer

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.erase

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.caller_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.caller_exact

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.erase_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.erase_actual

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.actual_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.actual_path

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Receipts

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.Lexical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.Lexical

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.motive

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.signedExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.signedExtension

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.signedBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.signedBody

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.signed_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.signed_unit

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.observeFuture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.observeFuture

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.signed_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.signed_future

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.reindex

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.pulledSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.pulledSection

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.signed_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.signed_substitution

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.point

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.reindex_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.reindex_point

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.observe

/-- info: 'Minerva.Verification.Issy.SignedReceiptLet.at_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SignedReceiptLet.at_call
